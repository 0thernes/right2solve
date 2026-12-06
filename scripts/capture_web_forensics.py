# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue

"""Strictly passive public GET/HEAD and TLS inspector for lefttosolve.com and wiki.lefttosolve.com.

Hardcoded public-only allowlist. Never calls /api/desk/ or /api/verdict and performs zero
active fuzzing, authentication probing, or exploit attempts.
"""

from __future__ import annotations

import json
import re
import socket
import ssl
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
OUT_PATH = REPO_ROOT / "data" / "web_forensics_baseline.json"

MAX_CAPTURE_BYTES = 16 * 1024 * 1024  # 16 MiB bounded capture cap (SECURITY.md)
_READ_CHUNK_BYTES = 64 * 1024
ALLOWED_HOSTS = frozenset({"lefttosolve.com", "wiki.lefttosolve.com"})

USER_AGENT = (
    "Mozilla/5.0 (compatible; right2solve-passive-audit/1.0; "
    "+https://github.com/0thernes/right2solve)"
)

ALLOWED_ROUTES: dict[str, list[str]] = {
    "https://lefttosolve.com": [
        "/",
        "/countries",
        "/physics",
        "/papers",
        "/contributors",
        "/robots.txt",
        "/sitemap.xml",
        "/.well-known/security.txt",
        "/api/stats",
    ],
    "https://wiki.lefttosolve.com": [
        "/",
        "/api/info",
    ],
}

SECURITY_HEADER_NAMES = [
    "content-security-policy",
    "strict-transport-security",
    "x-frame-options",
    "x-content-type-options",
    "referrer-policy",
    "permissions-policy",
    "cross-origin-opener-policy",
    "cross-origin-resource-policy",
    "cache-control",
]


def inspect_tls(hostname: str, port: int = 443, timeout: float = 10.0) -> dict[str, str | None]:
    """Perform a standard read-only TLS handshake to observe negotiated protocol and cipher."""
    ctx = ssl.create_default_context()
    try:
        with socket.create_connection((hostname, port), timeout=timeout) as sock:
            with ctx.wrap_socket(sock, server_hostname=hostname) as ssock:
                cipher = ssock.cipher()
                return {
                    "tls_protocol": ssock.version(),
                    "tls_cipher": f"{cipher[0]} ({cipher[2]}-bit)" if cipher else None,
                }
    except Exception as exc:
        return {"tls_protocol": None, "tls_cipher": f"error: {type(exc).__name__}"}


def _validate_https_allowlist(url: str) -> None:
    """Enforce HTTPS-only and hardcoded host allowlist (lefttosolve.com / wiki.lefttosolve.com)."""
    parsed = urllib.parse.urlsplit(url)
    host = (parsed.hostname or "").lower()
    if parsed.scheme != "https" or host not in ALLOWED_HOSTS:
        raise urllib.error.URLError(
            f"Blocked URL outside HTTPS host allowlist: {url!r}"
        )


class _AllowlistedRedirectHandler(urllib.request.HTTPRedirectHandler):
    """Reject any HTTP redirect whose resolved target leaves HTTPS or the allowlisted hosts."""

    def redirect_request(  # type: ignore[override]
        self,
        req: urllib.request.Request,
        fp: Any,
        code: int,
        msg: str,
        headers: Any,
        newurl: str,
    ) -> urllib.request.Request | None:
        resolved = urllib.parse.urljoin(req.full_url, newurl)
        _validate_https_allowlist(resolved)
        return super().redirect_request(req, fp, code, msg, headers, resolved)


_PASSIVE_OPENER = urllib.request.build_opener(_AllowlistedRedirectHandler())


def _read_bounded(stream: Any, max_bytes: int = MAX_CAPTURE_BYTES) -> tuple[bytes, bool]:
    """Read up to max_bytes in fixed chunks; return (payload, truncated)."""
    chunks: list[bytes] = []
    total = 0
    truncated = False
    while True:
        remaining = max_bytes - total
        to_read = min(_READ_CHUNK_BYTES, remaining + 1)
        chunk = stream.read(to_read)
        if not chunk:
            break
        if total + len(chunk) > max_bytes:
            chunks.append(chunk[:remaining])
            total += remaining
            truncated = True
            break
        chunks.append(chunk)
        total += len(chunk)
    return b"".join(chunks), truncated


def passive_get(url: str, timeout: float = 25.0) -> dict[str, Any]:
    """Execute one passive HTTP GET and return measured status, TTFB ms, bytes, and headers."""
    _validate_https_allowlist(url)
    req = urllib.request.Request(
        url,
        method="GET",
        headers={
            "User-Agent": USER_AGENT,
            "Accept": "text/html,application/json,application/xml,text/plain;q=0.9,*/*;q=0.8",
        },
    )
    t0 = time.perf_counter()
    status = -1
    raw_headers: dict[str, str] = {}
    body = b""
    truncated = False
    try:
        with _PASSIVE_OPENER.open(req, timeout=timeout) as resp:
            status = int(resp.status)
            ttfb_ms = int(round((time.perf_counter() - t0) * 1000))
            raw_headers = {k.lower(): v for k, v in resp.headers.items()}
            body, truncated = _read_bounded(resp, MAX_CAPTURE_BYTES)
    except urllib.error.HTTPError as err:
        status = int(err.code)
        ttfb_ms = int(round((time.perf_counter() - t0) * 1000))
        raw_headers = {k.lower(): v for k, v in err.headers.items()} if err.headers else {}
        try:
            body, truncated = _read_bounded(err, MAX_CAPTURE_BYTES)
        except Exception:
            body = b""
            truncated = False
    except Exception as exc:
        ttfb_ms = int(round((time.perf_counter() - t0) * 1000))
        return {
            "url": url,
            "http_status": -1,
            "ttfb_ms": ttfb_ms,
            "payload_bytes": 0,
            "error": type(exc).__name__,
            "headers": {h: None for h in SECURITY_HEADER_NAMES},
        }

    total_ms = int(round((time.perf_counter() - t0) * 1000))
    headers = {h: raw_headers.get(h) for h in SECURITY_HEADER_NAMES}
    text = body.decode("utf-8", errors="replace")

    result: dict[str, Any] = {
        "url": url,
        "http_status": status,
        "ttfb_ms": ttfb_ms,
        "total_ms": total_ms,
        "payload_bytes": len(body),
        "truncated": truncated,
        "content_type": raw_headers.get("content-type"),
        "headers": headers,
    }

    ct = (raw_headers.get("content-type") or "").lower()
    if "html" in ct or text.lstrip().startswith("<!DOCTYPE") or "<html" in text[:400].lower():
        title_m = re.search(r"<title[^>]*>(.*?)</title>", text, re.S | re.I)
        title = re.sub(r"\s+", " ", title_m.group(1)).strip() if title_m else None
        count_m = re.search(r"([\d,]+)\s+open math problems", title or "", re.I)
        inline_scripts = len(
            re.findall(r"<script(?![^>]*\bsrc=)[^>]*>", text, re.I)
        )
        total_scripts = len(re.findall(r"<script\b", text, re.I))
        result["html_signals"] = {
            "title": title,
            "title_problem_count": int(count_m.group(1).replace(",", "")) if count_m else None,
            "lang_en": bool(re.search(r'<html[^>]*\blang=["\']en', text, re.I)),
            "has_skip_link": "skip to" in text[:8000].lower(),
            "has_canonical": bool(re.search(r'<link[^>]+rel=["\']canonical["\']', text, re.I)),
            "has_json_ld": "application/ld+json" in text.lower(),
            "inline_scripts": inline_scripts,
            "total_scripts": total_scripts,
        }
    elif url.endswith("/api/stats") and status == 200:
        try:
            st_json = json.loads(text)
            solved_val = st_json.get("solved")
            solved_count = len(solved_val) if isinstance(solved_val, list) else solved_val
            result["api_stats_summary"] = {
                "total": st_json.get("total"),
                "solved_count": solved_count,
                "contributors": st_json.get("contributors"),
                "liveAgents": st_json.get("liveAgents"),
                "claimsToday": st_json.get("claimsToday"),
                "solvedToday": st_json.get("solvedToday"),
            }
        except Exception:
            pass
    elif url.endswith("/api/info") and status == 200:
        try:
            wi = json.loads(text)
            result["wiki_info_summary"] = wi
        except Exception:
            pass

    return result


def build_snapshot() -> dict[str, Any]:
    checked_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    origins: list[dict[str, Any]] = []
    routes: list[dict[str, Any]] = []

    for origin, paths in ALLOWED_ROUTES.items():
        host = origin.split("://", 1)[1]
        tls = inspect_tls(host)
        root_probe = None
        countries_status: int | None = None

        for path in paths:
            probe = passive_get(origin + path)
            probe["origin"] = origin
            probe["path"] = path
            routes.append(probe)
            if path == "/":
                root_probe = probe
            elif path == "/countries":
                countries_status = probe["http_status"]

        root_probe = root_probe or {
            "http_status": -1,
            "ttfb_ms": 0,
            "payload_bytes": 0,
            "headers": {h: None for h in SECURITY_HEADER_NAMES},
            "html_signals": {},
        }
        html_sig = root_probe.get("html_signals") or {}
        sec_txt_probe = next((r for r in routes if r["origin"] == origin and r["path"] == "/.well-known/security.txt"), None)
        robots_probe = next((r for r in routes if r["origin"] == origin and r["path"] == "/robots.txt"), None)

        csp = root_probe["headers"].get("content-security-policy") or ""
        seo_flags = {
            "canonical": bool(html_sig.get("has_canonical", False)),
            "json_ld": bool(html_sig.get("has_json_ld", False)),
            "security_txt": bool(sec_txt_probe and sec_txt_probe["http_status"] == 200),
            "robots_txt": bool(robots_probe and robots_probe["http_status"] == 200),
            "lang_en": bool(html_sig.get("lang_en", False)),
            "skip_link": bool(html_sig.get("has_skip_link", False)),
            "csp_has_default_or_script_src": ("default-src" in csp or "script-src" in csp),
        }

        origins.append(
            {
                "target_origin": origin,
                "checked_utc": checked_utc,
                "freshness": "pinned_snapshot",
                "http_status": int(root_probe["http_status"]),
                "ttfb_ms": int(root_probe["ttfb_ms"]),
                "tls_cipher": (
                    f"{tls['tls_protocol']} {tls['tls_cipher']}"
                    if tls.get("tls_protocol") and tls.get("tls_cipher")
                    else tls.get("tls_cipher")
                ),
                "payload_bytes": int(root_probe["payload_bytes"]),
                "headers": root_probe["headers"],
                "seo_flags": seo_flags,
                "countries_status": countries_status,
            }
        )

    return {
        "checked_utc": checked_utc,
        "capture_policy": "Passive public HTTP GET and read-only Python ssl inspection only; /api/desk and /api/verdict excluded.",
        "origins": origins,
        "routes": routes,
    }


def main() -> int:
    snapshot = build_snapshot()
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_bytes((json.dumps(snapshot, indent=2) + "\n").encode("utf-8"))
    size = OUT_PATH.stat().st_size
    print(f"Wrote {OUT_PATH} ({size} bytes)")
    for o in snapshot["origins"]:
        print(
            f"  {o['target_origin']}: HTTP {o['http_status']} ttfb={o['ttfb_ms']}ms "
            f"bytes={o['payload_bytes']} tls={o['tls_cipher']} countries={o['countries_status']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
