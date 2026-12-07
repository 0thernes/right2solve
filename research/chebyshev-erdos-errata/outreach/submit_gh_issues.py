#!/usr/bin/env python3
"""
Non-PR GitHub Review-Report & Errata Issue Batch Launcher.

Reads all structured Markdown reports in `outreach/review-reports/*.md`,
generates clickable pre-filled GitHub Issue URLs (`outreach/ONE_CLICK_ISSUES.md`)
matching `lefttosolve2/open-math-agents/.github/ISSUE_TEMPLATE/review-report.yml`
(ZERO Pull Requests!), and optionally submits them directly via `gh issue create`
when invoked with `--execute` after the owner runs `gh auth login -h github.com`.

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
License: Apache-2.0
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import shutil
import subprocess
import sys
import urllib.parse


def parse_report(path: pathlib.Path) -> dict:
    text = path.read_text(encoding="utf-8")
    m = re.match(r"^---\r?\n(.*?)\r?\n---\r?\n(.*)$", text, flags=re.DOTALL)
    if not m:
        raise ValueError(f"Missing YAML frontmatter in {path}")
    fm_raw, body = m.group(1), m.group(2).strip()
    meta: dict = {}
    for line in fm_raw.splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        key, val = line.split(":", 1)
        key = key.strip()
        val = val.strip()
        if val.startswith("[") and val.endswith("]"):
            meta[key] = json.loads(val)
        elif (val.startswith('"') and val.endswith('"')) or (val.startswith("'") and val.endswith("'")):
            meta[key] = val[1:-1]
        else:
            meta[key] = val
    meta["file"] = path.name
    meta["body"] = body
    return meta


def build_prefilled_url(rep: dict) -> str:
    repo = rep["target_repo"]
    params: dict[str, str] = {"title": rep["title"]}
    if rep.get("template"):
        params["template"] = rep["template"]
    if rep.get("labels"):
        params["labels"] = ",".join(rep["labels"])
    if rep.get("template") == "review-report.yml":
        params["problem"] = rep.get("problem", "")
        params["kind"] = rep.get("kind", "")
        if rep.get("pr"):
            params["pr"] = rep["pr"]
        # Extract evidence section cleanly for the template's `details` field
        ev_m = re.search(r"### Evidence\r?\n(.*?)(?:\r?\n### Independence|\Z)", rep["body"], flags=re.DOTALL)
        params["details"] = ev_m.group(1).strip() if ev_m else rep["body"]
    else:
        params["body"] = rep["body"]
    qs = urllib.parse.urlencode(params, quote_via=urllib.parse.quote)
    return f"https://github.com/{repo}/issues/new?{qs}"


def write_one_click_index(reports: list[dict], out_path: pathlib.Path) -> None:
    lines = [
        "# One-Click Non-PR GitHub Issue & Review-Report Index",
        "",
        "> **Zero Pull Requests.** Every entry below opens a pre-filled GitHub Issue directly on the upstream repository using the official `review-report.yml` template (for LTS mathematical/loophole reports) or a standard issue (for verifier patches, frontier integrity, and constructive advances).",
        ">",
        "> To submit all reports automatically from the command line once authenticated:",
        "> ```bash",
        "> gh auth login -h github.com",
        "> python outreach/submit_gh_issues.py --execute",
        "> ```",
        "",
        "| # | Target Repo | Problem / Scope | Finding | File | Direct Non-PR Issue Link |",
        "|---:|---|---|---|---|---|",
    ]
    for i, rep in enumerate(reports, 1):
        url = build_prefilled_url(rep)
        lines.append(
            f"| {i:02d} | `{rep['target_repo']}` | `{rep.get('problem', '')}` | {rep.get('kind', '')} | "
            f"[`{rep['file']}`](review-reports/{rep['file']}) | [Open Pre-Filled Issue]({url}) |"
        )
    lines.append("")
    out_path.write_text("\n".join(lines), encoding="utf-8", newline="\n")


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate one-click non-PR GitHub issues or submit via `gh issue create`")
    ap.add_argument(
        "--reports-dir",
        type=pathlib.Path,
        default=pathlib.Path(__file__).resolve().parent / "review-reports",
    )
    ap.add_argument(
        "--index-out",
        type=pathlib.Path,
        default=pathlib.Path(__file__).resolve().parent / "ONE_CLICK_ISSUES.md",
    )
    ap.add_argument("--only", nargs="*", help="Optional filename prefixes to filter (e.g. 01 04 05)")
    ap.add_argument("--execute", action="store_true", help="Actually create GitHub issues using authenticated `gh` CLI")
    args = ap.parse_args()

    files = sorted(args.reports_dir.glob("*.md"))
    if args.only:
        files = [f for f in files if any(f.name.startswith(p) for p in args.only)]
    reports = [parse_report(f) for f in files]
    if not reports:
        raise SystemExit(f"No review reports found in {args.reports_dir}")

    write_one_click_index(reports, args.index_out)
    print(f"Wrote {len(reports)} pre-filled non-PR issue links to {args.index_out}")

    if not args.execute:
        for i, rep in enumerate(reports, 1):
            print(f"  [DRY-RUN {i:02d}] {rep['target_repo']} :: {rep['title']}")
        return 0

    if shutil.which("gh") is None:
        raise SystemExit("ERROR: `gh` CLI not found on PATH.")
    chk = subprocess.run(["gh", "auth", "status"], capture_output=True, text=True)
    if chk.returncode != 0:
        raise SystemExit(
            "ERROR: `gh` is not authenticated. Run `gh auth login -h github.com` first, then re-run with --execute.\n"
            + (chk.stderr or chk.stdout)
        )

    for i, rep in enumerate(reports, 1):
        cmd = [
            "gh",
            "issue",
            "create",
            "--repo",
            rep["target_repo"],
            "--title",
            rep["title"],
            "--body",
            rep["body"],
        ]
        for lbl in rep.get("labels") or []:
            cmd.extend(["--label", lbl])
        print(f"[{i:02d}/{len(reports):02d}] Creating issue on {rep['target_repo']}: {rep['title']}")
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode != 0:
            print(f"  FAILED (rc={r.returncode}): {r.stderr.strip()}", file=sys.stderr)
            return r.returncode
        print(f"  CREATED: {r.stdout.strip()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
