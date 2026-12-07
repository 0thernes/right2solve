#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Sanctioned Non-PR GitHub Issues Dispatcher for `lefttosolve2/open-math-agents`.

Reads `errata/REVIEW_REPORTS_MANIFEST.json`, checks live open issues on
`lefttosolve2/open-math-agents` to avoid duplicates, validates `gh auth status`
for `@0thernes`, and files official `review-report` / `infra-proposal` issues
with polite rate-limiting. NEVER opens pull requests.

Usage:
  python scripts/dispatch_review_reports.py --dry-run
  python scripts/dispatch_review_reports.py --execute --max-issues 5
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
import urllib.parse
import urllib.request
from pathlib import Path

R2S = Path(__file__).resolve().parent.parent
MANIFEST = R2S / "errata" / "REVIEW_REPORTS_MANIFEST.json"


def check_existing_open_issue(repo: str, problem_id: str) -> list[int]:
    """Query public GitHub search API for already-open review issues on problem_id."""
    q = urllib.parse.quote(f'repo:{repo} is:issue is:open "{problem_id}"')
    url = f"https://api.github.com/search/issues?q={q}&per_page=5"
    req = urllib.request.Request(url, headers={"User-Agent": "Right2Solve-Dispatcher/1.0"})
    try:
        with urllib.request.urlopen(req, timeout=15) as r:
            data = json.loads(r.read().decode("utf-8"))
        return [it["number"] for it in data.get("items", [])]
    except Exception:
        return []


def strip_html_comments(text: str) -> str:
    lines = [ln for ln in text.splitlines() if not (ln.strip().startswith("<!--") and ln.strip().endswith("-->"))]
    return "\n".join(lines).strip() + "\n"


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--dry-run", action="store_true", default=True, help="Preview without filing (default)")
    parser.add_argument("--execute", action="store_true", help="Actually create issues via authenticated `gh` CLI")
    parser.add_argument("--max-issues", type=int, default=5, help="Rate-limit cap per run")
    parser.add_argument("--sleep-seconds", type=float, default=3.0, help="Delay between issue creations")
    args = parser.parse_args()

    live = bool(args.execute)
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    repo = manifest["target_repo"]
    all_items = manifest["review_reports"] + manifest["infra_reports"]

    if live:
        chk = subprocess.run(["gh", "auth", "status"], capture_output=True, text=True)
        if chk.returncode != 0:
            print("[BLOCKED] `gh auth status` failed. Run `gh auth login -h github.com` as `0thernes` first.", file=sys.stderr)
            print(chk.stderr or chk.stdout, file=sys.stderr)
            sys.exit(2)

    filed = 0
    for item in all_items:
        pid = item.get("problem_id") or item["title"][:40]
        body_path = R2S / item["body_file"]
        assert body_path.exists(), f"Missing dossier {body_path}"
        existing = check_existing_open_issue(repo, pid) if item.get("problem_id") else []
        if existing:
            print(f"[SKIP-DUP] {pid}: already has open issue(s) {existing} on {repo}")
            continue
        if not live:
            print(f"[DRY-RUN] Would file non-PR issue on {repo}:")
            print(f"          title : {item['title']}")
            print(f"          labels: {item['labels']}")
            print(f"          body  : {item['body_file']}")
            continue
        if filed >= args.max_issues:
            print(f"[STOP] Reached --max-issues={args.max_issues} polite cap.")
            break
        clean_body = strip_html_comments(body_path.read_text(encoding="utf-8"))
        cmd = ["gh", "issue", "create", "-R", repo, "--title", item["title"], "--body", clean_body]
        for lbl in item["labels"]:
            cmd += ["--label", lbl]
        res = subprocess.run(cmd, capture_output=True, text=True)
        if res.returncode != 0:
            print(f"[ERROR] Failed filing {pid}: {res.stderr or res.stdout}", file=sys.stderr)
            sys.exit(res.returncode)
        print(f"[FILED] {pid} -> {res.stdout.strip()}")
        filed += 1
        time.sleep(args.sleep_seconds)

    print(f"[DONE] mode={'EXECUTE' if live else 'DRY-RUN'}, total_candidates={len(all_items)}, filed={filed}")


if __name__ == "__main__":
    main()
