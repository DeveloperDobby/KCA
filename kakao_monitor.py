from __future__ import annotations

import argparse
import hashlib
import os
import re
import socket
import ssl
import sys
import time
import traceback
from concurrent.futures import ThreadPoolExecutor, as_completed, wait
from email.utils import parsedate_to_datetime
from threading import Lock
from dataclasses import dataclass
from datetime import datetime, timezone
from typing import Any, Iterable
from urllib.parse import quote, urlparse
from zoneinfo import ZoneInfo

import requests
from requests.adapters import HTTPAdapter
from urllib3 import exceptions as urllib3_exceptions
from urllib3.util.retry import Retry

DEFAULT_POSTS_API_TEMPLATE = (
    "https://pf.kakao.com/rocket-web/web/profiles/{profile_id}/posts?includePinnedPost=true"
)
DEFAULT_CHANNEL_URL_TEMPLATE = "https://pf.kakao.com/{profile_id}/posts"
DEFAULT_TIMEZONE = "Asia/Seoul"
DEFAULT_CHECK_INTERVAL_SECONDS = 60
# Workflow timeout is 359 minutes. Default loop duration stays slightly under it for clean shutdown.
DEFAULT_RUN_DURATION_SECONDS = 21_480
# 같은 장애가 계속될 때 다시 알리는 최소 간격(리마인더). 복구 알림은 이 값과 상관없이 즉시 보냅니다.
DEFAULT_ERROR_ALERT_COOLDOWN_SECONDS = 10_800
# 일시적인 끊김에 @멘션이 울리지 않도록, 연속 N회 실패해야 첫 장애 알림을 보냅니다.
DEFAULT_ERROR_ALERT_AFTER_FAILURES = 3
# 일반 장애는 채널별 60 → 120초로 제한합니다. 접근 제한은 별도의 상한을 적용합니다.
DEFAULT_ERROR_BACKOFF_MAX_SECONDS = 120
DEFAULT_RATE_LIMIT_BACKOFF_MAX_SECONDS = 300
# requests timeout=(연결, 응답). 카카오 API 는 평소 1초 안에 응답하므로 짧게 잡고 재시도로 보완합니다.
DEFAULT_CONNECT_TIMEOUT_SECONDS = 5.0
DEFAULT_READ_TIMEOUT_SECONDS = 15.0
DEFAULT_HTTP_RETRIES = 1
MAX_SEEN_IDS_PER_CHANNEL = 1_000
RETRY_STATUS_CODES = (500, 502, 503, 504)
DISCORD_SEND_LOCK = Lock()
DISCORD_CONTENT_LIMIT = 1_990

LEVEL_ICON = {
    "success": "✅",
    "info": "ℹ️",
    "warning": "⚠️",
    "error": "🚨",
    "new": "📢",
}

HTTP_STATUS_HINTS = {
    400: "잘못된 요청",
    401: "인증 필요",
    403: "접근 거부 — 카카오가 이 IP/요청을 차단했을 가능성",
    404: "채널 또는 API 경로 없음 — 채널 ID 나 API 주소 확인 필요",
    410: "삭제된 채널/리소스",
    429: "요청 과다(Rate limit) — 확인 간격을 늘려야 함",
}


@dataclass(frozen=True)
class ChannelTarget:
    profile_id: str
    api_url: str
    channel_url: str
    target_key: str


@dataclass(frozen=True)
class KakaoPost:
    post_id: str
    url: str
    title: str
    body: str = ""
    published_at: str = ""
    image_url: str = ""
    raw_published_at: int | None = None
    raw_updated_at: int | None = None
    raw_created_at: int | None = None


@dataclass
class HttpSettings:
    session: requests.Session
    connect_timeout: float
    read_timeout: float
    retries: int


@dataclass(frozen=True)
class ChannelStatus:
    successes: int = 0
    errors: int = 0
    consecutive_failures: int = 0
    error: str = ""
    started_text: str = ""
    next_check: float = 0.0


class KakaoFetchError(RuntimeError):
    """카카오 요청 실패. kind 로 실패 계층을 구분합니다.

    network: HTTP 응답 자체를 받지 못함 (시간 초과, 연결 거부/끊김, DNS, TLS)
    http:    HTTP 응답은 받았지만 4xx/5xx
    payload: 200 응답이지만 JSON 이 아니거나 게시글을 찾지 못함
    """

    def __init__(
        self,
        kind: str,
        reason: str,
        *,
        channel: str,
        status: int | None = None,
        elapsed: float | None = None,
        attempts: int | None = None,
        retry_after: float | None = None,
    ) -> None:
        self.kind = kind
        self.reason = reason
        self.channel = channel
        self.status = status
        self.elapsed = elapsed
        self.attempts = attempts
        self.retry_after = retry_after
        super().__init__(f"{reason}{self.timing_text()}")

    def timing_text(self) -> str:
        parts: list[str] = []
        if self.attempts and self.attempts > 1:
            parts.append(f"최대 {self.attempts}회 시도")
        if self.elapsed is not None:
            parts.append(f"{self.elapsed:.1f}초")
        return f" ({', '.join(parts)})" if parts else ""


class AllChannelsFailed(RuntimeError):
    """한 회차에서 성공한 채널이 하나도 없을 때. 원인별로 묶은 요약을 메시지로 가집니다."""

    def __init__(self, total: int, failures: list[tuple[str, BaseException]], skipped: list[str]) -> None:
        self.total = total
        self.failures = failures
        self.skipped = skipped
        super().__init__(self.summary())

    def kinds(self) -> set[str]:
        return {error.kind if isinstance(error, KakaoFetchError) else "other" for _, error in self.failures}

    def statuses(self) -> set[int]:
        return {
            error.status
            for _, error in self.failures
            if isinstance(error, KakaoFetchError) and error.status is not None
        }

    def summary(self) -> str:
        head = f"모든 채널 실패 — 실패 {len(self.failures)}"
        if self.skipped:
            head += f" · 건너뜀 {len(self.skipped)}"
        head += f" / 전체 {self.total}"

        groups: dict[str, list[tuple[str, BaseException]]] = {}
        for masked, error in self.failures:
            if isinstance(error, KakaoFetchError):
                reason = error.reason
            else:
                reason = f"{type(error).__name__}: {short_error_text(error)}"
            groups.setdefault(reason, []).append((masked, error))

        lines = [head]
        for reason, items in groups.items():
            channels = ", ".join(masked for masked, _ in items)
            fetch_errors = [error for _, error in items if isinstance(error, KakaoFetchError)]
            timings = [error.elapsed for error in fetch_errors if error.elapsed is not None]
            attempts = max((error.attempts or 1 for error in fetch_errors), default=1)
            extra = ""
            if timings:
                extra = f" (채널당 최대 {max(timings):.1f}초"
                extra += f", 최대 {attempts}회 시도)" if attempts > 1 else ")"
            lines.append(f"• {reason}: {channels}{extra}")

        if self.skipped:
            shown = ", ".join(self.skipped[:3])
            if len(self.skipped) > 3:
                shown += f" 외 {len(self.skipped) - 3}개"
            lines.append(f"• 건너뜀(같은 서버에 닿지 않아 이번 회차 생략): {shown}")
        return "\n".join(lines)

    def hint(self) -> str:
        kinds = self.kinds()
        statuses = self.statuses()
        if kinds == {"network"}:
            return (
                "HTTP 응답 자체를 못 받았습니다(시간 초과/연결 실패). 채널 ID·API 주소 문제라면 404 같은 "
                "상태 코드가 옵니다. 이 실행 환경(러너 IP)에서 pf.kakao.com 접속이 막혔을 가능성이 큽니다 → "
                "워크플로를 다시 실행(새 러너·새 IP)해 확인하고, 계속되면 국내 네트워크의 self-hosted runner 로 옮기세요."
            )
        if statuses & {403, 429}:
            return "카카오가 요청을 거부하고 있습니다(403/429). 확인 간격을 늘리거나 실행 위치(IP)를 바꿔 보세요."
        if statuses == {404}:
            return "채널을 찾지 못했습니다. KAKAO_PROFILE_IDS 의 채널 ID 를 확인하세요."
        if "payload" in kinds:
            return "응답은 받았지만 형식이 예상과 다릅니다. 카카오 웹 API 구조가 바뀌었는지 확인하세요."
        return ""


def env_bool(name: str, default: bool = False) -> bool:
    raw = os.environ.get(name)
    if raw is None:
        return default
    return raw.strip().lower() in {"1", "true", "yes", "y", "on"}


def env_int(name: str, default: int, *, minimum: int = 1) -> int:
    raw = os.environ.get(name)
    if raw is None or raw.strip() == "":
        return default
    try:
        value = int(raw)
    except ValueError:
        log(f"Invalid integer for {name}. Falling back to {default}.")
        return default
    return max(minimum, value)


def env_float(name: str, default: float, *, minimum: float) -> float:
    raw = os.environ.get(name)
    if raw is None or raw.strip() == "":
        return default
    try:
        value = float(raw)
    except ValueError:
        log(f"Invalid number for {name}. Falling back to {default}.")
        return default
    return max(minimum, value)


def now_text(tz_name: str = DEFAULT_TIMEZONE) -> str:
    try:
        tz = ZoneInfo(tz_name)
    except Exception:
        tz = timezone.utc
    return datetime.now(tz).strftime("%Y-%m-%d %H:%M:%S %Z")


def timestamp_ms_to_text(value: Any, tz_name: str = DEFAULT_TIMEZONE) -> str:
    if value in (None, ""):
        return ""
    try:
        timestamp = int(value) / 1000
    except (TypeError, ValueError):
        return ""
    try:
        tz = ZoneInfo(tz_name)
    except Exception:
        tz = timezone.utc
    return datetime.fromtimestamp(timestamp, tz).strftime("%Y-%m-%d %H:%M:%S %Z")


def format_duration(seconds: float) -> str:
    total = max(0, int(round(seconds)))
    hours, rest = divmod(total, 3600)
    minutes, secs = divmod(rest, 60)
    if hours:
        return f"{hours}시간 {minutes}분" if minutes else f"{hours}시간"
    if minutes:
        return f"{minutes}분 {secs}초" if secs else f"{minutes}분"
    return f"{secs}초"


def log(message: str) -> None:
    print(f"[{now_text()}] {message}", flush=True)


def clean_text(value: str, *, max_len: int = 900) -> str:
    text = re.sub(r"[ \t\r\f\v]+", " ", value or "")
    text = re.sub(r"\n{3,}", "\n\n", text).strip()
    if len(text) > max_len:
        return text[: max_len - 1].rstrip() + "…"
    return text


def short_error_text(error: BaseException, *, max_len: int = 160) -> str:
    text = str(error).strip() or type(error).__name__
    # urllib3 메시지에 섞이는 "<...Connection object at 0x7f...>:" 같은 객체 표기를 제거합니다.
    text = re.sub(r"<[^<>]*? object at 0x[0-9a-fA-F]+>:?\s*", "", text)
    return clean_text(text, max_len=max_len)


def raw_discord_mention() -> str:
    """Read the mention target from Secrets.

    Preferred Secret: DISCORD_MENTION
      - 123456789012345678  -> user mention <@123456789012345678>
      - everyone / @everyone -> server-wide @everyone mention
      - here / @here         -> online-members @here mention
      - <@123...>, <@&123...>, @everyone, @here are also accepted as-is.

    Backward compatibility: if DISCORD_MENTION is empty, DISCORD_USER_ID is used.
    """
    return (
        os.environ.get("DISCORD_MENTION", "").strip()
        or os.environ.get("DISCORD_USER_ID", "").strip()
    )


def normalize_discord_mention(raw: str) -> tuple[str, dict[str, Any]]:
    value = (raw or "").strip()
    if not value:
        return "", {"parse": []}

    lowered = value.lower()
    if lowered in {"everyone", "@everyone"}:
        return "@everyone ", {"parse": ["everyone"]}
    if lowered in {"here", "@here"}:
        return "@here ", {"parse": ["everyone"]}

    user_match = re.fullmatch(r"<@!?(\d+)>", value) or re.fullmatch(r"(\d+)", value)
    if user_match:
        user_id = user_match.group(1)
        return f"<@{user_id}> ", {"parse": [], "users": [user_id]}

    role_match = re.fullmatch(r"<@&(\d+)>", value)
    if role_match:
        role_id = role_match.group(1)
        return f"<@&{role_id}> ", {"parse": [], "roles": [role_id]}

    # Unknown values are rendered as plain text but mention parsing is disabled
    # so a malformed Secret cannot unexpectedly ping people.
    log("Invalid DISCORD_MENTION/DISCORD_USER_ID value. Mention will be sent as plain text without ping.")
    return f"{value} ", {"parse": []}


def discord_mention() -> str:
    mention, _ = normalize_discord_mention(raw_discord_mention())
    return mention


def allowed_mentions() -> dict[str, Any]:
    _, mentions = normalize_discord_mention(raw_discord_mention())
    return mentions


def target_key(profile_id: str) -> str:
    """Mask profile ids in logs without storing or committing target ids."""
    return hashlib.sha256(profile_id.encode("utf-8")).hexdigest()


def normalize_profile_id(raw: str) -> str:
    value = (raw or "").strip()
    if not value:
        return ""

    # Secret에는 plain profile id, 채널 URL, rocket-web API URL 중 아무 형식이나 넣을 수 있습니다.
    if value.startswith("http://") or value.startswith("https://"):
        parsed = urlparse(value)
        path_parts = [part for part in parsed.path.split("/") if part]
        if "profiles" in path_parts:
            index = path_parts.index("profiles")
            if index + 1 < len(path_parts):
                value = path_parts[index + 1]
        elif path_parts:
            value = path_parts[0]

    value = value.strip().rstrip("/")
    if not re.fullmatch(r"[A-Za-z0-9_\-+.]+", value):
        raise ValueError("Invalid Kakao profile id format in KAKAO_PROFILE_IDS secret.")
    return value


def split_profile_ids(raw: str) -> list[str]:
    candidates = re.split(r"[\s,;]+", raw or "")
    ids: list[str] = []
    seen: set[str] = set()
    for candidate in candidates:
        if not candidate.strip():
            continue
        profile_id = normalize_profile_id(candidate)
        if profile_id and profile_id not in seen:
            ids.append(profile_id)
            seen.add(profile_id)
    return ids


def load_profile_ids_from_env() -> list[str]:
    raw = os.environ.get("KAKAO_PROFILE_IDS", "").strip()
    if not raw:
        raw = os.environ.get("KAKAO_PROFILE_ID", "").strip()
    return split_profile_ids(raw)


def template_value(template: str, profile_id: str) -> str:
    return template.format(profile_id=quote(profile_id, safe=""))


def build_targets(profile_ids: Iterable[str]) -> list[ChannelTarget]:
    api_template = os.environ.get("KAKAO_POSTS_API_TEMPLATE", DEFAULT_POSTS_API_TEMPLATE).strip()
    channel_template = os.environ.get("KAKAO_CHANNEL_URL_TEMPLATE", DEFAULT_CHANNEL_URL_TEMPLATE).strip()

    targets: list[ChannelTarget] = []
    for profile_id in profile_ids:
        targets.append(
            ChannelTarget(
                profile_id=profile_id,
                api_url=template_value(api_template, profile_id),
                channel_url=template_value(channel_template, profile_id),
                target_key=target_key(profile_id),
            )
        )
    return targets


def build_session(retries: int) -> requests.Session:
    """카카오 요청 전용 Session: 연결 재사용(keep-alive) + 일시적 오류 자동 재시도."""
    retry = Retry(
        total=retries,
        connect=retries,
        read=retries,
        status=retries,
        backoff_factor=1.0,
        status_forcelist=RETRY_STATUS_CODES,
        allowed_methods=frozenset({"GET"}),
        raise_on_status=False,
        # 429는 여기서 재시도하지 않고 채널별 스케줄러에서 Retry-After를 적용합니다.
        respect_retry_after_header=False,
    )
    adapter = HTTPAdapter(max_retries=retry, pool_connections=1, pool_maxsize=2)
    session = requests.Session()
    session.mount("https://", adapter)
    session.mount("http://", adapter)
    return session


def request_headers(profile_id: str) -> dict[str, str]:
    referer = template_value(DEFAULT_CHANNEL_URL_TEMPLATE, profile_id)
    return {
        "User-Agent": (
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
            "AppleWebKit/537.36 (KHTML, like Gecko) "
            "Chrome/126.0.0.0 Safari/537.36"
        ),
        "Accept": "application/json, text/plain, */*",
        "Accept-Language": "ko-KR,ko;q=0.9,en-US;q=0.8,en;q=0.7",
        "Cache-Control": "no-cache",
        "Pragma": "no-cache",
        "Referer": referer,
    }


def exception_chain(error: BaseException) -> list[BaseException]:
    """requests → urllib3 → socket 으로 감싸진 예외를 모두 펼칩니다."""
    chain: list[BaseException] = []
    queue: list[BaseException | None] = [error]
    seen: set[int] = set()
    while queue:
        current = queue.pop(0)
        if current is None or id(current) in seen:
            continue
        seen.add(id(current))
        chain.append(current)
        reason = getattr(current, "reason", None)
        if isinstance(reason, BaseException):
            queue.append(reason)
        queue.extend(arg for arg in current.args if isinstance(arg, BaseException))
        queue.append(current.__cause__)
        queue.append(current.__context__)
    return chain


def _first_instance(chain: list[BaseException], *types: Any) -> BaseException | None:
    wanted = tuple(item for item in types if isinstance(item, type))
    if not wanted:
        return None
    return next((error for error in chain if isinstance(error, wanted)), None)


def describe_network_error(error: BaseException, *, connect_timeout: float, read_timeout: float) -> str:
    """HTTP 응답 없이 끝난 요청의 실제 원인을 사람이 읽을 수 있게 분류합니다.

    재시도를 켜면 requests 는 ReadTimeout 도 ConnectionError 로 감싸서 올리므로
    예외 클래스 이름이 아니라 내부 원인 체인을 기준으로 판단합니다.
    """
    chain = exception_chain(error)
    # 가장 안쪽의 OS 오류 문구(예: Connection refused)를 우선 쓰고, 없으면 가장 안쪽 예외를 씁니다.
    os_error = next(
        (item for item in reversed(chain) if isinstance(item, OSError) and getattr(item, "strerror", None)),
        None,
    )
    if os_error is not None:
        detail = f" ({os_error.strerror})"
    elif len(chain) > 1:
        leaf = chain[-1]
        detail = f" ({type(leaf).__name__}: {short_error_text(leaf, max_len=100)})"
    else:
        detail = ""

    if _first_instance(chain, getattr(urllib3_exceptions, "NameResolutionError", None), socket.gaierror):
        return f"DNS 조회 실패 — 카카오 서버 주소를 찾지 못함{detail}"
    if _first_instance(chain, urllib3_exceptions.ReadTimeoutError, requests.exceptions.ReadTimeout):
        return f"응답 시간 초과(ReadTimeout) — 연결 후 {read_timeout:g}초 동안 응답 없음"
    if _first_instance(chain, urllib3_exceptions.ProxyError, requests.exceptions.ProxyError):
        return f"프록시 연결 실패{detail}"
    if _first_instance(chain, urllib3_exceptions.SSLError, ssl.SSLError, requests.exceptions.SSLError):
        return f"TLS/SSL 오류{detail}"
    if _first_instance(chain, urllib3_exceptions.NewConnectionError):
        return f"연결 실패{detail}"
    if _first_instance(chain, urllib3_exceptions.ConnectTimeoutError, requests.exceptions.ConnectTimeout):
        return f"연결 시간 초과(ConnectTimeout) — {connect_timeout:g}초 동안 TCP 연결 응답 없음"
    if _first_instance(
        chain,
        ConnectionResetError,
        ConnectionAbortedError,
        BrokenPipeError,
        urllib3_exceptions.ProtocolError,
    ):
        return f"서버가 연결을 끊음{detail}"
    if _first_instance(chain, requests.exceptions.Timeout, socket.timeout, TimeoutError):
        return "시간 초과"
    return f"{type(error).__name__}: {short_error_text(error)}"


def describe_http_status(status: int) -> str:
    hint = HTTP_STATUS_HINTS.get(status)
    if hint is None and 500 <= status < 600:
        hint = "카카오 서버 오류"
    return f"HTTP {status}" + (f" — {hint}" if hint else "")


def parse_retry_after(value: str | None) -> float | None:
    """HTTP Retry-After (delta-seconds or HTTP-date), with invalid values ignored."""
    if not value:
        return None
    value = value.strip()
    try:
        if value.isascii() and value.isdecimal():
            return float(int(value))
        when = parsedate_to_datetime(value)
        if when.tzinfo is None:
            when = when.replace(tzinfo=timezone.utc)
        return max(0.0, (when - datetime.now(timezone.utc)).total_seconds())
    except (ValueError, TypeError, OverflowError):
        return None


def fetch_json(target: ChannelTarget, *, http: HttpSettings) -> dict[str, Any]:
    masked = target.target_key[:12]
    started = time.monotonic()
    try:
        response = http.session.get(
            target.api_url,
            headers=request_headers(target.profile_id),
            timeout=(http.connect_timeout, http.read_timeout),
        )
    except requests.RequestException as error:
        raise KakaoFetchError(
            "network",
            describe_network_error(error, connect_timeout=http.connect_timeout, read_timeout=http.read_timeout),
            channel=masked,
            elapsed=time.monotonic() - started,
            attempts=http.retries + 1,
        ) from error

    elapsed = time.monotonic() - started
    if response.status_code >= 400:
        preview = clean_text(response.text[:300].replace("\n", " "), max_len=200)
        log(f"Channel {masked} got HTTP {response.status_code} in {elapsed:.1f}s. Body preview: {preview}")
        raise KakaoFetchError(
            "http",
            describe_http_status(response.status_code),
            channel=masked,
            status=response.status_code,
            elapsed=elapsed,
            retry_after=parse_retry_after(response.headers.get("Retry-After")),
        )

    try:
        payload = response.json()
    except ValueError as error:
        content_type = response.headers.get("Content-Type", "?")
        preview = clean_text(response.text[:300].replace("\n", " "), max_len=120)
        raise KakaoFetchError(
            "payload",
            f"JSON 이 아닌 응답(HTTP {response.status_code}, {content_type}) — 차단/점검 페이지일 수 있음. "
            f"미리보기: {preview}",
            channel=masked,
            status=response.status_code,
            elapsed=elapsed,
        ) from error

    if not isinstance(payload, dict):
        raise KakaoFetchError(
            "payload",
            f"예상하지 못한 응답 형식({type(payload).__name__})",
            channel=masked,
            elapsed=elapsed,
        )
    return payload


def content_parts_to_text(contents: Any) -> str:
    if not isinstance(contents, list):
        return ""
    parts: list[str] = []
    for part in contents:
        if not isinstance(part, dict):
            continue
        value = str(part.get("v", "") or "").strip()
        if value:
            parts.append(value)
    return clean_text("\n".join(parts), max_len=1800)


def best_image_url(media: Any) -> str:
    if not isinstance(media, list):
        return ""
    for item in media:
        if not isinstance(item, dict) or item.get("type") != "image":
            continue
        for key in ("xlarge_url", "large_url", "url", "medium_url", "small_url"):
            url = str(item.get(key, "") or "").strip()
            if url:
                return url.replace("http://", "https://", 1)
    return ""


def default_post_url(profile_id: str, post_id: str) -> str:
    return f"https://pf.kakao.com/{quote(profile_id, safe='')}/{quote(post_id, safe='')}"


def parse_post(raw: dict[str, Any], *, profile_id: str, tz_name: str) -> KakaoPost | None:
    post_id = str(raw.get("id", "") or "").strip()
    if not post_id:
        return None

    title = clean_text(str(raw.get("title", "") or ""), max_len=220)
    body = content_parts_to_text(raw.get("contents"))
    permalink = str(raw.get("permalink", "") or "").strip() or default_post_url(profile_id, post_id)
    permalink = permalink.replace("http://", "https://", 1)

    published_raw = raw.get("published_at")
    updated_raw = raw.get("updated_at")
    created_raw = raw.get("created_at")
    published_at = timestamp_ms_to_text(published_raw, tz_name)

    if not title:
        first_line = body.splitlines()[0].strip() if body else ""
        title = clean_text(first_line, max_len=120) or f"카카오 채널 새 소식 {post_id}"

    return KakaoPost(
        post_id=post_id,
        url=permalink,
        title=title,
        body=body,
        published_at=published_at,
        image_url=best_image_url(raw.get("media")),
        raw_published_at=int(published_raw) if isinstance(published_raw, int) else None,
        raw_updated_at=int(updated_raw) if isinstance(updated_raw, int) else None,
        raw_created_at=int(created_raw) if isinstance(created_raw, int) else None,
    )


def extract_api_posts(payload: dict[str, Any], *, profile_id: str, tz_name: str) -> list[KakaoPost]:
    """Support both /web/profiles/{id}/posts and /web/v2/profiles/{id} payloads."""
    raw_posts: list[Any] = []

    if isinstance(payload.get("items"), list):
        raw_posts = payload["items"]

    if not raw_posts and isinstance(payload.get("cards"), list):
        for card in payload["cards"]:
            if isinstance(card, dict) and card.get("type") == "post" and isinstance(card.get("posts"), list):
                raw_posts = card["posts"]
                break

    posts: list[KakaoPost] = []
    seen: set[str] = set()
    for raw in raw_posts:
        if not isinstance(raw, dict):
            continue
        post = parse_post(raw, profile_id=profile_id, tz_name=tz_name)
        if post is None or post.post_id in seen:
            continue
        seen.add(post.post_id)
        posts.append(post)
    return posts


def fetch_posts(target: ChannelTarget, *, tz_name: str, http: HttpSettings) -> list[KakaoPost]:
    masked = target.target_key[:12]
    log(f"Fetching Kakao posts API for channel {masked}.")
    payload = fetch_json(target, http=http)
    posts = extract_api_posts(payload, profile_id=target.profile_id, tz_name=tz_name)
    if not posts:
        keys = ", ".join(sorted(str(key) for key in payload.keys())[:8]) or "없음"
        raise KakaoFetchError(
            "payload",
            f"게시글을 하나도 찾지 못함 — API 응답 구조가 바뀌었을 수 있음 (응답 키: {keys})",
            channel=masked,
        )
    return posts


def build_discord_payload(post: KakaoPost, *, channel_url: str, tz_name: str) -> dict[str, Any]:
    title = clean_text(post.title, max_len=250) or "카카오 채널 새 소식"
    body = clean_text(post.body, max_len=1500)
    published = post.published_at or "알 수 없음"

    content_lines = [
        f"{discord_mention()}{LEVEL_ICON['new']} **카카오 채널 새 소식 감지**",
        f"> {title}",
        post.url,
    ]

    embed: dict[str, Any] = {
        "title": title[:256],
        "url": post.url,
        "description": body or "내용 미리보기가 없습니다.",
        "fields": [
            {"name": "게시글 ID", "value": f"`{post.post_id}`", "inline": True},
            {"name": "게시 시각", "value": f"`{published}`", "inline": True},
            {"name": "확인 시각", "value": f"`{now_text(tz_name)}`", "inline": True},
            {"name": "채널", "value": channel_url, "inline": False},
        ],
    }
    if post.image_url:
        embed["image"] = {"url": post.image_url}

    return {
        "content": "\n".join(content_lines)[:1900],
        "embeds": [embed],
        "allowed_mentions": allowed_mentions(),
    }


def build_system_payload(
    *,
    title: str,
    body: str,
    level: str,
    tz_name: str,
    mention: bool = True,
) -> dict[str, Any]:
    icon = LEVEL_ICON.get(level, "ℹ️")
    header = f"{discord_mention() if mention else ''}{icon} **{title}**"
    footer = f"**Time:** `{now_text(tz_name)}`"
    # 여러 줄 본문도 줄마다 인용(>) 처리합니다. 빈 줄은 문단 구분으로 둡니다.
    quoted = "\n".join(f"> {line}" if line.strip() else "" for line in body.splitlines())
    budget = DISCORD_CONTENT_LIMIT - len(header) - len(footer) - 4
    if len(quoted) > budget:
        quoted = quoted[: budget - 1].rstrip() + "…"
    return {
        "content": "\n".join([header, quoted, "", footer]),
        "allowed_mentions": allowed_mentions() if mention else {"parse": []},
    }


def send_discord(payload: dict[str, Any]) -> None:
    webhook = os.environ.get("DISCORD_WEBHOOK_URL", "").strip()
    if not webhook:
        raise RuntimeError("DISCORD_WEBHOOK_URL secret is empty.")
    # One webhook: serialize sends to avoid bursts from parallel channel workers.
    # Never expose the webhook URL in exception messages or tracebacks.
    with DISCORD_SEND_LOCK:
        try:
            with requests.post(webhook, json=payload, timeout=20) as response:
                response.raise_for_status()
        except requests.RequestException as error:
            status = error.response.status_code if error.response is not None else None
            detail = f"HTTP {status}" if status is not None else type(error).__name__
            raise RuntimeError(f"Discord webhook failed: {detail}") from None


def trim_seen_ids(seen_ids: set[str], current_posts: list[KakaoPost]) -> set[str]:
    """Prevent the in-memory set from growing without bound during a long run."""
    if len(seen_ids) <= MAX_SEEN_IDS_PER_CHANNEL:
        return seen_ids
    current_ids = [post.post_id for post in current_posts]
    kept = list(dict.fromkeys(current_ids + list(seen_ids)))[:MAX_SEEN_IDS_PER_CHANNEL]
    return set(kept)


def check_target_once(
    target: ChannelTarget,
    seen_by_channel: dict[str, set[str]],
    *,
    tz_name: str,
    notify_on_bootstrap: bool,
    http: HttpSettings,
) -> tuple[int, bool]:
    masked = target.target_key[:12]
    current_posts = fetch_posts(target, tz_name=tz_name, http=http)
    current_ids = {post.post_id for post in current_posts}

    if target.target_key not in seen_by_channel:
        seen_by_channel[target.target_key] = set(current_ids)
        log(f"Baseline listed for channel {masked}. Existing posts: {len(current_ids)}. No old-news alerts sent.")
        if notify_on_bootstrap:
            send_discord(
                build_system_payload(
                    title="카카오 채널 감시 기준 목록 생성 완료",
                    body=(
                        f"채널 {masked}의 기존 소식 {len(current_ids)}개를 이번 실행의 기준 목록으로 메모리에 저장했습니다. "
                        "이번 실행 중 새로 올라오는 소식만 알림을 보냅니다."
                    ),
                    level="success",
                    tz_name=tz_name,
                )
            )
        return 0, True

    seen_ids = seen_by_channel[target.target_key]
    new_posts = [post for post in current_posts if post.post_id not in seen_ids]

    sent = 0
    if new_posts:
        for post in reversed(new_posts):
            send_discord(build_discord_payload(post, channel_url=target.channel_url, tz_name=tz_name))
            seen_ids.add(post.post_id)
            sent += 1
            log(f"Discord alert sent for channel {masked}, post {post.post_id}.")
    else:
        log(f"No new Kakao posts for channel {masked}.")

    # 현재 API에 보이는 모든 id도 seen에 합쳐서 같은 실행 안에서 중복 알림을 막습니다.
    seen_ids.update(current_ids)
    seen_by_channel[target.target_key] = trim_seen_ids(seen_ids, current_posts)
    log(f"Done for channel {masked}. Current posts: {len(current_posts)}, new alerts: {sent}.")
    return sent, True


def check_with_own_session(
    target: ChannelTarget,
    *,
    tz_name: str,
    notify_on_bootstrap: bool,
    connect_timeout: float,
    read_timeout: float,
    retries: int,
) -> tuple[int, bool]:
    with build_session(retries) as session:
        return check_target_once(
            target, {}, tz_name=tz_name, notify_on_bootstrap=notify_on_bootstrap,
            http=HttpSettings(session, connect_timeout, read_timeout, retries),
        )


def run_once(
    targets: list[ChannelTarget],
    *,
    tz_name: str,
    notify_on_bootstrap: bool,
    http: HttpSettings,
) -> int:
    if not targets:
        raise RuntimeError("No Kakao profile ids configured. Set the KAKAO_PROFILE_IDS GitHub Secret.")
    total_sent = 0
    failures: list[tuple[str, BaseException]] = []
    with ThreadPoolExecutor(max_workers=len(targets), thread_name_prefix="kakao-once") as pool:
        futures = {
            pool.submit(
                check_with_own_session, target, tz_name=tz_name,
                notify_on_bootstrap=notify_on_bootstrap,
                connect_timeout=http.connect_timeout, read_timeout=http.read_timeout,
                retries=http.retries,
            ): target for target in targets
        }
        for future in as_completed(futures):
            target = futures[future]
            try:
                sent, _ = future.result()
                total_sent += sent
            except Exception as error:
                failures.append((target.target_key[:12], error))
                log(f"Channel {target.target_key[:12]} failed: {error}")
    if len(failures) == len(targets):
        raise AllChannelsFailed(total=len(targets), failures=failures, skipped=[])
    log(f"All-channel check finished. channels={len(targets)}, successes={len(targets)-len(failures)}, alerts={total_sent}.")
    return total_sent


def backoff_interval(base: int, consecutive_failures: int, maximum: int) -> int:
    """Start-to-start target interval: base, 2*base, ... capped at maximum."""
    return min(max(base, maximum), base * 2 ** min(max(0, consecutive_failures - 1), 16))


def next_check_time(
    started: float,
    finished: float,
    interval: int,
    consecutive_failures: int,
    error: Exception | None,
    error_backoff_max: int,
    rate_limit_backoff_max: int,
) -> float:
    if error is None:
        return max(finished, started + interval)
    restricted = isinstance(error, KakaoFetchError) and error.status in {403, 429}
    maximum = rate_limit_backoff_max if restricted else error_backoff_max
    period = backoff_interval(interval, consecutive_failures, maximum)
    next_at = max(finished, started + period)
    # A server-specified cooldown starts at the end of the failed request and
    # takes priority over our own cap. Other channels have their own schedules.
    if isinstance(error, KakaoFetchError) and error.retry_after is not None:
        next_at = max(next_at, finished + error.retry_after)
    return next_at


def run_channel_loop(
    target: ChannelTarget,
    *,
    deadline: float,
    interval_seconds: int,
    tz_name: str,
    notify_on_bootstrap: bool,
    http: HttpSettings,
    error_backoff_max_seconds: int,
    rate_limit_backoff_max_seconds: int,
    statuses: dict[str, ChannelStatus],
    status_lock: Any,
) -> ChannelStatus:
    """One channel, one worker, one HTTP session, one private seen-ID map."""
    key = target.target_key
    masked = key[:12]
    seen_by_channel: dict[str, set[str]] = {}
    state = ChannelStatus()
    with build_session(http.retries) as session:
        own_http = HttpSettings(session, http.connect_timeout, http.read_timeout, http.retries)
        while time.monotonic() < deadline:
            started = time.monotonic()
            error: Exception | None = None
            try:
                check_target_once(target, seen_by_channel, tz_name=tz_name,
                                  notify_on_bootstrap=notify_on_bootstrap, http=own_http)
            except Exception as exc:
                error = exc
                log(f"Channel {masked} failed: {exc}")
                if not isinstance(exc, KakaoFetchError):
                    log(traceback.format_exc())
            finished = time.monotonic()
            failures = state.consecutive_failures + 1 if error is not None else 0
            next_at = next_check_time(started, finished, interval_seconds, failures, error,
                                      error_backoff_max_seconds, rate_limit_backoff_max_seconds)
            if error is None and state.consecutive_failures:
                log(f"Channel {masked} recovered after {state.consecutive_failures} failure(s).")
            state = ChannelStatus(
                successes=state.successes + int(error is None),
                errors=state.errors + int(error is not None),
                consecutive_failures=failures,
                error=short_error_text(error, max_len=220) if error is not None else "",
                started_text=(state.started_text or now_text(tz_name)) if error is not None else "",
                next_check=next_at,
            )
            with status_lock:
                statuses[key] = state
            sleep_seconds = max(0.0, min(next_at, deadline) - time.monotonic())
            log(f"Channel {masked}: check took {finished-started:.1f}s; failures={failures}; sleeping {sleep_seconds:.1f}s.")
            if sleep_seconds > 0:
                time.sleep(sleep_seconds)
    return state


def build_channel_health_payload(
    active: dict[str, ChannelStatus],
    reported: set[str],
    *,
    total: int,
    tz_name: str,
    cooldown: int,
) -> dict[str, Any]:
    now = time.monotonic()
    recovered = reported - active.keys()
    lines = []
    if active:
        lines.append(f"연속 장애 기준에 도달한 채널: {len(active)}/{total}개 (채널별 독립 재확인)")
        for key, status in sorted(active.items()):
            lines.append(f"• {key[:12]}: {status.consecutive_failures}회 실패 · 시작 {status.started_text} · "
                         f"다음 확인 약 {format_duration(max(0, status.next_check-now))} 후 · {status.error}")
        lines.append(f"장애가 계속되면 {format_duration(cooldown)}마다 다시 알립니다.")
    if recovered:
        lines.append("복구된 채널: " + ", ".join(sorted(key[:12] for key in recovered)))
    if not active:
        title, level = "카카오 채널 감시 복구", "success"
    elif not reported:
        title, level = "카카오 채널 감시 장애", "error"
    else:
        title, level = "카카오 채널 감시 장애 현황", "warning"
    return build_system_payload(title=title, body="\n".join(lines), level=level,
                                tz_name=tz_name, mention=bool(active and not reported))


def run_loop(
    targets: list[ChannelTarget],
    *,
    tz_name: str,
    notify_on_bootstrap: bool,
    interval_seconds: int,
    duration_seconds: int,
    error_discord: bool,
    error_alert_cooldown_seconds: int,
    error_alert_after_failures: int,
    error_backoff_max_seconds: int,
    rate_limit_backoff_max_seconds: int,
    http: HttpSettings,
) -> int:
    """Independent monotonic schedules; aggregate health alerts without blocking polling."""
    if not targets:
        raise RuntimeError("No Kakao profile ids configured. Set the KAKAO_PROFILE_IDS GitHub Secret.")
    deadline = time.monotonic() + duration_seconds
    statuses = {target.target_key: ChannelStatus() for target in targets}
    status_lock = Lock()
    reported: set[str] = set()
    last_alert = float("-inf")
    retry_alert_at = float("-inf")
    webhook_ready = error_discord and bool(os.environ.get("DISCORD_WEBHOOK_URL", "").strip())
    log(f"Loop mode: channels={len(targets)}, independent workers={len(targets)}, "
        f"interval={interval_seconds}s, duration={duration_seconds}s, "
        f"backoff_max={error_backoff_max_seconds}s, rate_limit_max={rate_limit_backoff_max_seconds}s, "
        "state=memory-only")

    def check_health() -> None:
        nonlocal reported, last_alert, retry_alert_at
        if not webhook_ready:
            return
        with status_lock:
            active = {key: status for key, status in statuses.items()
                      if status.consecutive_failures >= error_alert_after_failures}
        now = time.monotonic()
        changed = set(active) != reported
        reminder = bool(active) and now - last_alert >= error_alert_cooldown_seconds
        if now < retry_alert_at or not (changed or reminder):
            return
        try:
            send_discord(build_channel_health_payload(active, reported, total=len(targets),
                         tz_name=tz_name, cooldown=error_alert_cooldown_seconds))
        except Exception as error:
            log(f"Failed to send channel health alert: {error}")
            retry_alert_at = time.monotonic() + min(60, interval_seconds)
        else:
            reported = set(active)
            last_alert = time.monotonic()
            retry_alert_at = float("-inf")

    with ThreadPoolExecutor(max_workers=len(targets), thread_name_prefix="kakao") as pool:
        futures = [pool.submit(
            run_channel_loop, target, deadline=deadline, interval_seconds=interval_seconds,
            tz_name=tz_name, notify_on_bootstrap=notify_on_bootstrap, http=http,
            error_backoff_max_seconds=error_backoff_max_seconds,
            rate_limit_backoff_max_seconds=rate_limit_backoff_max_seconds,
            statuses=statuses, status_lock=status_lock,
        ) for target in targets]
        while True:
            _, pending = wait(futures, timeout=1)
            check_health()
            if not pending:
                break
        results = [future.result() for future in futures]
    successes = sum(result.successes for result in results)
    errors = sum(result.errors for result in results)
    log(f"Loop mode finished. checks={successes+errors}, successes={successes}, errors={errors}.")
    return 0 if successes else 1


def main() -> int:
    parser = argparse.ArgumentParser(description="Kakao Channel JSON API new-post Discord notifier")
    parser.add_argument(
        "--profile-ids",
        default="",
        help="Comma, space, or newline separated Kakao profile ids. Prefer KAKAO_PROFILE_IDS secret in GitHub Actions.",
    )
    parser.add_argument("--timezone", default=os.environ.get("TIMEZONE", DEFAULT_TIMEZONE))
    parser.add_argument(
        "--notify-on-bootstrap",
        action="store_true",
        default=env_bool("KAKAO_NOTIFY_ON_BOOTSTRAP", False),
        help="Send a Discord message after this execution builds its in-memory baseline. Default: false.",
    )
    parser.add_argument(
        "--loop",
        action="store_true",
        default=env_bool("KAKAO_LOOP", False),
        help="Keep running and check repeatedly inside one workflow execution.",
    )
    parser.add_argument(
        "--interval-seconds",
        type=int,
        default=env_int("CHECK_INTERVAL_SECONDS", DEFAULT_CHECK_INTERVAL_SECONDS, minimum=1),
        help="Target start-to-start interval per channel in --loop mode. Default: 60.",
    )
    parser.add_argument(
        "--duration-seconds",
        type=int,
        default=env_int("RUN_DURATION_SECONDS", DEFAULT_RUN_DURATION_SECONDS, minimum=1),
        help="Maximum runtime in --loop mode. Default: 21480, 358 minutes.",
    )
    parser.add_argument(
        "--error-alert-cooldown-seconds",
        type=int,
        default=env_int("ERROR_ALERT_COOLDOWN_SECONDS", DEFAULT_ERROR_ALERT_COOLDOWN_SECONDS, minimum=1),
        help="While an outage continues, minimum seconds between reminder alerts. Default: 10800.",
    )
    parser.add_argument(
        "--error-alert-after-failures",
        type=int,
        default=env_int("ERROR_ALERT_AFTER_FAILURES", DEFAULT_ERROR_ALERT_AFTER_FAILURES, minimum=1),
        help="Consecutive failed checks before the first Discord error alert. Default: 3.",
    )
    parser.add_argument(
        "--error-backoff-max-seconds",
        type=int,
        default=env_int("ERROR_BACKOFF_MAX_SECONDS", DEFAULT_ERROR_BACKOFF_MAX_SECONDS, minimum=1),
        help="Per-channel backoff cap for ordinary errors. Default: 120.",
    )
    parser.add_argument(
        "--rate-limit-backoff-max-seconds",
        type=int,
        default=env_int("RATE_LIMIT_BACKOFF_MAX_SECONDS", DEFAULT_RATE_LIMIT_BACKOFF_MAX_SECONDS, minimum=1),
        help="Per-channel backoff cap for 403/429; Retry-After takes priority. Default: 300.",
    )
    parser.add_argument(
        "--connect-timeout",
        type=float,
        default=env_float("KAKAO_CONNECT_TIMEOUT_SECONDS", DEFAULT_CONNECT_TIMEOUT_SECONDS, minimum=0.1),
        help="Seconds to wait for the TCP/TLS connection to Kakao. Default: 5.",
    )
    parser.add_argument(
        "--read-timeout",
        type=float,
        default=env_float("KAKAO_READ_TIMEOUT_SECONDS", DEFAULT_READ_TIMEOUT_SECONDS, minimum=0.1),
        help="Seconds to wait for Kakao's response after connecting. Default: 15.",
    )
    parser.add_argument(
        "--http-retries",
        type=int,
        default=env_int("KAKAO_HTTP_RETRIES", DEFAULT_HTTP_RETRIES, minimum=0),
        help="Automatic retries per request for timeouts, dropped connections and 5xx. Default: 1.",
    )
    parser.add_argument(
        "--no-error-discord",
        action="store_true",
        help="Do not send Discord error alerts.",
    )
    args = parser.parse_args()

    if min(args.interval_seconds, args.duration_seconds, args.error_alert_after_failures,
           args.error_alert_cooldown_seconds, args.error_backoff_max_seconds, args.rate_limit_backoff_max_seconds) < 1:
        parser.error("Intervals, duration and alert thresholds must be positive.")
    if args.connect_timeout <= 0 or args.read_timeout <= 0:
        parser.error("HTTP timeouts must be positive.")

    profile_ids = split_profile_ids(args.profile_ids) if args.profile_ids.strip() else load_profile_ids_from_env()
    targets = build_targets(profile_ids)
    retries = max(0, args.http_retries)
    http = HttpSettings(
        session=build_session(retries),
        connect_timeout=args.connect_timeout,
        read_timeout=args.read_timeout,
        retries=retries,
    )

    try:
        if args.loop:
            return run_loop(
                targets,
                tz_name=args.timezone,
                notify_on_bootstrap=args.notify_on_bootstrap,
                interval_seconds=args.interval_seconds,
                duration_seconds=args.duration_seconds,
                error_discord=not args.no_error_discord,
                error_alert_cooldown_seconds=args.error_alert_cooldown_seconds,
                error_alert_after_failures=args.error_alert_after_failures,
                error_backoff_max_seconds=args.error_backoff_max_seconds,
                rate_limit_backoff_max_seconds=args.rate_limit_backoff_max_seconds,
                http=http,
            )

        # One-shot mode has no previous state to compare against, so it only builds the baseline in memory.
        run_once(
            targets,
            tz_name=args.timezone,
            notify_on_bootstrap=args.notify_on_bootstrap,
            http=http,
        )
        return 0
    except Exception as error:
        log(f"Fatal: {error}")
        log(traceback.format_exc())
        if not args.no_error_discord and os.environ.get("DISCORD_WEBHOOK_URL", "").strip():
            body = str(error)
            if isinstance(error, AllChannelsFailed) and error.hint():
                body += f"\n\n💡 {error.hint()}"
            try:
                send_discord(
                    build_system_payload(
                        title="카카오 채널 감시 오류",
                        body=body,
                        level="error",
                        tz_name=args.timezone,
                    )
                )
            except Exception as discord_error:
                log(f"Failed to send error alert to Discord: {discord_error}")
        return 1
    finally:
        http.session.close()


if __name__ == "__main__":
    sys.exit(main())
