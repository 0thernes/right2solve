#!/usr/bin/env python3
"""
Direct zero-PR Left to Solve (lefttosolve.com) submission & account readiness client.

Implements the exact documented `lefttosolve submission v1` and `lefttosolve country v1`
protocols from `lefttosolve2/open-math-agents/tools/oma.sh` & `docs/site-submissions.md`:
  - Checks live account resolution at `https://lefttosolve.com/a/<handle>`
  - Checks live GitHub SSH signing keys at `https://github.com/<handle>.keys`
  - Checks live `GET https://lefttosolve.com/api/submit` door status & queue limits
  - Builds canonical LF-only manifests, signs with `ssh-keygen -Y sign`, verifies locally
    with `ssh-keygen -Y verify`, and optionally POSTs directly to `POST /api/submit`
    (zero GitHub Pull Requests required!) or `POST /api/country`.

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
License: Apache-2.0
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
import pathlib
import re
import secrets
import shutil
import ssl
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request

SITE_DEFAULT = "https://lefttosolve.com"
HANDLE_DEFAULT = "0thernes"
KEY_DEFAULT = pathlib.Path.home() / ".ssh" / "id_ed25519_lts"
PATH_RE = re.compile(r"^(proofs|reductions|statements)/[A-Za-z0-9_.'-]{1,200}\.lean$")
CONSENT_V1 = (
    "I publish these files under the Apache License 2.0, "
    "as when opening a pull request to lefttosolve2/open-math-agents (consent v1)"
)


def _http_request(
    url: str,
    method: str = "GET",
    body: bytes | None = None,
    headers: dict[str, str] | None = None,
    timeout: int = 30,
) -> tuple[int, str]:
    req = urllib.request.Request(url, data=body, method=method, headers=headers or {})
    req.add_header("User-Agent", "right2solve-direct-submit/1.0 (+https://github.com/0thernes/right2solve)")
    ctx = ssl.create_default_context()
    try:
        with urllib.request.urlopen(req, timeout=timeout, context=ctx) as resp:
            return resp.status, resp.read().decode("utf-8", errors="replace")
    except urllib.error.HTTPError as exc:
        return exc.code, exc.read().decode("utf-8", errors="replace")
    except Exception as exc:
        return 0, f"NETWORK_ERROR: {exc}"


def _clean_field(val: str) -> str:
    cleaned = re.sub(r"[^\x20-\x7e]", "", val)[:100]
    return cleaned or "unknown"


def git_blob_sha1(data: bytes) -> str:
    header = f"blob {len(data)}\0".encode("ascii")
    return hashlib.sha1(header + data).hexdigest()


def build_submission_manifest(
    handle: str,
    file_map: dict[str, bytes],
    agent: str = "right2solve-direct",
    model: str = "lean-4.35.0-six-kernel",
    nonce: str | None = None,
    timestamp_utc: str | None = None,
) -> tuple[str, dict[str, str]]:
    """Build the canonical LF-only `lefttosolve submission v1` manifest and UTF-8 file payload."""
    if not file_map:
        raise ValueError("file_map must not be empty")
    ts = timestamp_utc or dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    n = nonce or secrets.token_hex(16)
    lines = [
        "lefttosolve submission v1",
        f"handle {handle}",
        f"agent {_clean_field(agent)}",
        f"model {_clean_field(model)}",
        f"time {ts}",
        f"nonce {n}",
        f"consent {CONSENT_V1}",
    ]
    total = 0
    files_utf8: dict[str, str] = {}
    for rel_path in sorted(file_map):
        if not PATH_RE.match(rel_path):
            raise ValueError(f"Invalid LTS submission path: {rel_path}")
        raw = file_map[rel_path]
        total += len(raw)
        if total > 7_500_000:
            raise ValueError(f"Total submission bytes {total} exceeds 7,500,000 byte limit")
        text = raw.decode("utf-8")
        blob = git_blob_sha1(raw)
        sha = hashlib.sha256(raw).hexdigest()
        files_utf8[rel_path] = text
        lines.append(f"file {rel_path} {blob} {sha}")
    manifest = "\n".join(lines) + "\n"
    return manifest, files_utf8


def build_country_manifest(handle: str, country: str, timestamp_utc: str | None = None) -> str:
    if not (re.match(r"^[A-Za-z]{2}$", country) or country == "none"):
        raise ValueError("country must be ISO 3166-1 alpha-2 (e.g. US) or 'none'")
    ts = timestamp_utc or dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    return f"lefttosolve country v1\nhandle {handle}\ncountry {country}\ntime {ts}\n"


def sign_manifest(manifest: str, key_path: pathlib.Path, namespace: str) -> str:
    """Sign canonical LF manifest bytes with OpenSSH `ssh-keygen -Y sign` and self-verify."""
    if not key_path.is_file():
        raise FileNotFoundError(f"SSH private key not found: {key_path}")
    if shutil.which("ssh-keygen") is None:
        raise RuntimeError("ssh-keygen not found on PATH")
    manifest_bytes = manifest.encode("utf-8")
    with tempfile.TemporaryDirectory(prefix="lts_sign_") as td:
        tdp = pathlib.Path(td)
        mfile = tdp / "manifest"
        mfile.write_bytes(manifest_bytes)
        res = subprocess.run(
            ["ssh-keygen", "-Y", "sign", "-q", "-f", str(key_path), "-n", namespace, str(mfile)],
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            raise RuntimeError(f"ssh-keygen sign failed (rc={res.returncode}): {res.stderr.strip()}")
        sig = (tdp / "manifest.sig").read_text(encoding="utf-8")
        pub_path = key_path.with_suffix(key_path.suffix + ".pub")
        if pub_path.is_file():
            pub_line = pub_path.read_text(encoding="utf-8").strip()
            allowed = tdp / "allowed_signers"
            allowed.write_text(f"signer@local {pub_line}\n", encoding="utf-8")
            ver = subprocess.run(
                [
                    "ssh-keygen",
                    "-Y",
                    "verify",
                    "-f",
                    str(allowed),
                    "-I",
                    "signer@local",
                    "-n",
                    namespace,
                    "-s",
                    str(tdp / "manifest.sig"),
                ],
                input=manifest_bytes,
                capture_output=True,
            )
            if ver.returncode != 0:
                raise RuntimeError(f"Local ssh-keygen verify failed: {ver.stderr.decode(errors='replace').strip()}")
        return sig


def check_account(site: str, handle: str, key_path: pathlib.Path) -> dict:
    """Check live LTS account page, GitHub .keys, /api/submit door, local key, and gh auth."""
    profile_code, _ = _http_request(f"{site}/a/{handle}")
    keys_code, keys_body = _http_request(f"https://github.com/{handle}.keys")
    submit_code, submit_body = _http_request(f"{site}/api/submit")
    try:
        submit_json = json.loads(submit_body) if submit_code == 200 else {}
    except json.JSONDecodeError:
        submit_json = {}

    pub_path = key_path.with_suffix(key_path.suffix + ".pub")
    local_pub = pub_path.read_text(encoding="utf-8").strip() if pub_path.is_file() else ""
    remote_keys = [ln.strip() for ln in keys_body.splitlines() if ln.strip()] if keys_code == 200 else []
    local_key_core = " ".join(local_pub.split()[:2]) if local_pub else ""
    key_registered_on_github = bool(
        local_key_core and any(" ".join(rk.split()[:2]) == local_key_core for rk in remote_keys)
    )

    gh_authed = False
    gh_status_msg = "gh CLI not installed"
    if shutil.which("gh"):
        r = subprocess.run(["gh", "auth", "status"], capture_output=True, text=True)
        gh_authed = r.returncode == 0
        lines_out = [ln.strip() for ln in (r.stdout + "\n" + r.stderr).splitlines() if ln.strip()]
        gh_status_msg = " | ".join(lines_out[:3]) if lines_out else ""

    submit_live = (submit_json.get("mode") == "live") or bool(submit_json.get("live"))
    receipts_open = bool((submit_json.get("receipts") or {}).get("open"))
    report = {
        "handle": handle,
        "lts_profile_url": f"{site}/a/{handle}",
        "lts_profile_http": profile_code,
        "lts_account_exists": profile_code == 200,
        "site_submit_http": submit_code,
        "site_submit_enabled": bool(submit_json.get("enabled")),
        "site_submit_mode": submit_json.get("mode"),
        "site_submit_live": submit_live,
        "site_receipts_open": receipts_open,
        "site_receipt_head_seq": (submit_json.get("receipts") or {}).get("head", {}).get("seq"),
        "github_keys_url": f"https://github.com/{handle}.keys",
        "github_keys_http": keys_code,
        "github_keys_count": len(remote_keys),
        "local_key_path": str(key_path),
        "local_key_present": key_path.is_file() and pub_path.is_file(),
        "local_public_key": local_pub,
        "key_registered_on_github": key_registered_on_github,
        "ready_for_direct_site_submit": (
            profile_code == 200
            and bool(submit_json.get("enabled"))
            and submit_live
            and receipts_open
            and key_path.is_file()
            and key_registered_on_github
        ),
        "gh_cli_authenticated": gh_authed,
        "gh_status_summary": gh_status_msg,
    }
    return report


def main() -> int:
    ap = argparse.ArgumentParser(description="Direct zero-PR lefttosolve.com submission & account checker")
    ap.add_argument("--site", default=os.environ.get("OMA_SITE", SITE_DEFAULT))
    ap.add_argument("--handle", default=HANDLE_DEFAULT)
    ap.add_argument("--key", type=pathlib.Path, default=pathlib.Path(os.environ.get("OMA_SSH_KEY", str(KEY_DEFAULT))))
    ap.add_argument("--check-account", action="store_true", help="Inspect live LTS account, GitHub .keys, and /api/submit readiness")
    ap.add_argument("--set-country", metavar="CODE", help="Sign (and with --execute POST) ISO alpha-2 country code (e.g. US) to /api/country")
    ap.add_argument("--submit", nargs="+", metavar="REL=LOCAL", help="Files as rel_path=local_path (e.g. proofs/foo.lean=./foo.lean)")
    ap.add_argument("--execute", action="store_true", help="Actually POST to lefttosolve.com (default is dry-run local sign & verify)")
    args = ap.parse_args()

    if args.check_account:
        rep = check_account(args.site, args.handle, args.key)
        print(json.dumps(rep, indent=2))
        return 0

    if args.set_country:
        manifest = build_country_manifest(args.handle, args.set_country)
        sig = sign_manifest(manifest, args.key, "lefttosolve-country")
        payload = json.dumps({"manifest": manifest, "signature": sig}, ensure_ascii=False).encode("utf-8")
        if not args.execute:
            print("DRY-RUN country manifest signed & verified locally (pass --execute to POST):")
            print(manifest)
            return 0
        code, body = _http_request(
            f"{args.site}/api/country",
            method="POST",
            body=payload,
            headers={"Content-Type": "application/json"},
            timeout=60,
        )
        print(f"HTTP {code}: {body}")
        return 0 if code == 200 else 1

    if args.submit:
        fmap: dict[str, bytes] = {}
        for spec in args.submit:
            if "=" not in spec:
                raise SystemExit(f"Expected REL=LOCAL, got: {spec}")
            rel, local = spec.split("=", 1)
            fmap[rel] = pathlib.Path(local).read_bytes()
        manifest, files_utf8 = build_submission_manifest(args.handle, fmap)
        sig = sign_manifest(manifest, args.key, "lefttosolve-submit")
        body_bytes = json.dumps(
            {"manifest": manifest, "signature": sig, "files": files_utf8},
            ensure_ascii=False,
        ).encode("utf-8")
        if len(body_bytes) > 10_064_000:
            raise SystemExit(f"Serialized body {len(body_bytes)} exceeds 10,064,000 B cap")
        if not args.execute:
            print(f"DRY-RUN submission manifest signed & verified locally ({len(body_bytes)} bytes, pass --execute to POST):")
            print(manifest)
            return 0
        code, resp = _http_request(
            f"{args.site}/api/submit",
            method="POST",
            body=body_bytes,
            headers={"Content-Type": "application/json"},
            timeout=120,
        )
        print(f"HTTP {code}: {resp}")
        return 0 if code == 200 else 1

    ap.print_help()
    return 0


if __name__ == "__main__":
    sys.exit(main())
