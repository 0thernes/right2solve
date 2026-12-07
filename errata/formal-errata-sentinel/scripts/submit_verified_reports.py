#!/usr/bin/env python3
"""Safe, VERIFY.md- and SECURITY.md-compliant Review Report submitter for 0thernes -> lefttosolve2/open-math-agents.

SAFETY INVARIANTS:
- Defaults strictly to --dry-run (zero network writes unless --execute is explicitly passed).
- NEVER submits ERR-01 / ERR-02 (lexer bypass) as a public issue (SECURITY.md mandates Private Vulnerability Reporting).
- Checks live GitHub issues before posting to avoid duplicates.
- Enforces polite 3-second spacing between API calls (respecting GitHub secondary limits).
- Uses only the user's own explicit GITHUB_TOKEN environment variable (never bypasses auth/permissions).
"""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import sys
import time
import urllib.parse
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "outreach" / "RIGHT2SOLVE_SUBMISSION_MANIFEST.json"
UPSTREAM = "lefttosolve2/open-math-agents"


def gh_request(method: str, url: str, token: str | None = None, payload: dict | None = None) -> dict:
    headers = {
        "Accept": "application/vnd.github+json",
        "User-Agent": "0thernes-Right2Solve-Auditor",
    }
    if token:
        headers["Authorization"] = f"Bearer {token}"
    data = json.dumps(payload).encode("utf-8") if payload is not None else None
    if data is not None:
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def main() -> int:
    ap = argparse.ArgumentParser(description="Submit verified non-duplicate VERIFY.md Review Reports as 0thernes.")
    ap.add_argument("--execute", action="store_true", help="Actually POST issues using GITHUB_TOKEN (default is --dry-run).")
    ap.add_argument("--only", nargs="*", help="Optional subset of report IDs (e.g. ERR-03 ERR-04).")
    args = ap.parse_args()

    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    reports = manifest["non_duplicate_review_reports"]
    if args.only:
        want = set(args.only)
        reports = [r for r in reports if r["id"] in want]

    token = os.environ.get("GITHUB_TOKEN", "").strip()
    if args.execute and not token:
        print("[ERROR] --execute requires GITHUB_TOKEN in environment (authenticated as 0thernes).", file=sys.stderr)
        return 2

    if args.execute:
        me = gh_request("GET", "https://api.github.com/user", token=token)
        login = me.get("login", "")
        print(f"[AUTH] Authenticated GitHub user: @{login}")
        if login.lower() != "0thernes":
            print(f"[ERROR] Refusing to submit: authenticated as @{login}, expected @0thernes.", file=sys.stderr)
            return 3

    for rep in reports:
        assert rep["id"] not in {"ERR-01", "ERR-02"}, "SECURITY.md prohibits public issues for ERR-01/ERR-02!"
        md_path = ROOT / rep["file"]
        raw = md_path.read_text(encoding="utf-8")
        # Strip leading '# Title\n\n' so body begins directly with '### Problem or step id'
        body = raw.split("\n\n", 1)[1] if raw.startswith("# ") else raw
        title = rep["title"]

        # Duplicate guard against live open issues
        q = urllib.parse.quote(f"repo:{UPSTREAM} is:issue is:open {rep['problem']}")
        try:
            srch = gh_request("GET", f"https://api.github.com/search/issues?q={q}&per_page=5", token=token or None)
            open_cnt = srch.get("total_count", 0)
        except Exception as e:
            open_cnt = -1
            print(f"[WARN] Live duplicate check skipped ({e})")

        if not args.execute:
            print(f"[DRY-RUN] {rep['id']} ({rep['problem']}) | live_open={open_cnt} | title={title}")
            print(f"          body_chars={len(body)} | one-click URL ready in RIGHT2SOLVE_SUBMISSION_HUB.md")
            continue

        if open_cnt > 0:
            print(f"[SKIP] {rep['id']} ({rep['problem']}): {open_cnt} open issue(s) already exist — refusing to duplicate.")
            continue

        created = gh_request(
            "POST",
            f"https://api.github.com/repos/{UPSTREAM}/issues",
            token=token,
            payload={"title": title, "body": body, "labels": ["review-report"]},
        )
        print(f"[CREATED] {rep['id']} -> {created.get('html_url')}")
        time.sleep(3.0)

    if not args.execute:
        print("\nDry-run complete (0 external writes). Pass --execute with GITHUB_TOKEN to submit, or use the one-click links in outreach/RIGHT2SOLVE_SUBMISSION_HUB.md.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
