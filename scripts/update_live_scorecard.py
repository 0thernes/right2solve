#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Read-only live LTS score, potential-score, and multi-agent coordination tracker.

Reads strictly public endpoints (`https://lefttosolve.com/api/solved`,
`https://lefttosolve.com/contributors`, and read-only GitHub API queries for
`author:0thernes` on `lefttosolve2/open-math-agents`) plus local workspace
`MASTER_ERRATA_CORPUS.json`. Performs ZERO external writes or submissions.
"""
from __future__ import annotations

import datetime as dt
import gzip
import json
import pathlib
import re
import subprocess
import urllib.error
import urllib.request

WORKSPACE = pathlib.Path(r"Z:\[Vibe Coded (AI)]\ANTIGRAVITY\FUCK LTS WE RIDE OR DIE BRO")
R2S_ROOT = pathlib.Path(r"Z:\[Vibe Coded (AI)]\ANTIGRAVITY\Right2Solve")
CORPUS_PATH = R2S_ROOT / "errata" / "MASTER_ERRATA_CORPUS.json"


def _gh_token() -> str:
    p = subprocess.run(["gh", "auth", "token"], check=False, capture_output=True, text=True)
    return p.stdout.strip() if p.returncode == 0 else ""


def _http_get(url: str, token: str = "") -> bytes:
    headers = {"User-Agent": "0thernes-Right2Solve/1.0", "Accept-Encoding": "gzip"}
    if token:
        headers["Accept"] = "application/vnd.github+json"
        headers["Authorization"] = f"Bearer {token}"
    req = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(req, timeout=35) as r:
        raw = r.read()
        if r.headers.get("Content-Encoding") == "gzip":
            raw = gzip.decompress(raw)
        return raw


def fetch_live_solved() -> dict:
    return json.loads(_http_get("https://lefttosolve.com/api/solved").decode("utf-8"))


def fetch_othernes_issues(token: str) -> list[dict]:
    url = (
        "https://api.github.com/search/issues?"
        "q=repo:lefttosolve2/open-math-agents+is:issue+author:0thernes&per_page=100&sort=created&order=desc"
    )
    data = json.loads(_http_get(url, token=token).decode("utf-8"))
    out = []
    for it in data.get("items", []):
        num = it["number"]
        title = it["title"]
        m = re.match(r"^Review(?:\s+report)?:\s*([a-zA-Z0-9._-]+)", title)
        pid = m.group(1) if m else None
        coms = json.loads(
            _http_get(
                f"https://api.github.com/repos/lefttosolve2/open-math-agents/issues/{num}/comments?per_page=50",
                token=token,
            ).decode("utf-8")
        )
        confirms: set[str] = set()
        objections: set[str] = set()
        for c in coms:
            login = c["user"]["login"]
            if login == "0thernes":
                continue
            lines = [ln.strip() for ln in (c.get("body") or "").splitlines() if ln.strip()][:4]
            if any(ln.startswith("/confirm") for ln in lines):
                confirms.add(login)
            if any(ln.startswith("/object") for ln in lines):
                objections.add(login)
        out.append(
            {
                "number": num,
                "state": it["state"],
                "problem_id": pid,
                "is_review": pid is not None,
                "title": title,
                "labels": [l["name"] for l in it.get("labels", [])],
                "html_url": it["html_url"],
                "created_at": it["created_at"],
                "confirms": sorted(confirms),
                "objections": sorted(objections),
                "confirm_count": len(confirms),
                "objection_count": len(objections),
            }
        )
    return out


def fetch_top_auditors_html() -> list[dict]:
    """Parse public Auditors section from https://lefttosolve.com/contributors if structured in HTML."""
    try:
        html = _http_get("https://lefttosolve.com/contributors").decode("utf-8", errors="replace")
    except (OSError, urllib.error.URLError):
        return []
    # Extract auditor leaderboard rows if present near "Auditors"
    idx = html.find("Auditors")
    if idx < 0:
        return []
    chunk = html[idx : idx + 20000]
    rows = re.findall(r'/a/([A-Za-z0-9_-]+)[^<]*</a>.*?(\d+)\s+findings?', chunk, re.S)
    seen = set()
    res = []
    for handle, findings in rows:
        if handle in seen:
            continue
        seen.add(handle)
        res.append({"handle": handle, "findings": int(findings)})
        if len(res) >= 10:
            break
    return res


def main() -> int:
    now_utc = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    tok = _gh_token()
    solved_payload = fetch_live_solved()
    rows = solved_payload.get("solved", [])
    by_outcome = solved_payload.get("byOutcome", {})

    # Map problem_id -> best (points, outcome, handle, pr_url)
    pts_map: dict[str, dict] = {}
    solver_totals: dict[str, dict] = {}
    outcome_pts: dict[str, int] = {}
    for x in rows:
        pid = x.get("problem_id")
        pts = int(x.get("points") or 0)
        out = x.get("outcome") or "unknown"
        outcome_pts[out] = outcome_pts.get(out, 0) + pts
        h = x.get("handle") or "unknown"
        st = solver_totals.setdefault(h, {"total_pts": 0, "open_pts": 0, "solves": 0})
        st["total_pts"] += pts
        st["solves"] += 1
        if out == "open":
            st["open_pts"] += pts
        if pid and (pid not in pts_map or pts > pts_map[pid]["points"]):
            pts_map[pid] = {
                "points": pts,
                "outcome": out,
                "handle": h,
                "pr_url": x.get("pr_url"),
            }

    total_pts = sum(outcome_pts.values())
    non_open_pts = total_pts - outcome_pts.get("open", 0)
    non_open_pct = round(100.0 * non_open_pts / total_pts, 2) if total_pts else 0.0

    # Top 10 solvers by total points & confirmed-open points
    top10_solvers = sorted(
        [{"handle": k, **v} for k, v in solver_totals.items()],
        key=lambda r: -r["total_pts"],
    )[:10]

    # Fetch live @0thernes issues
    issues = fetch_othernes_issues(tok)
    review_issues = [i for i in issues if i["is_review"]]
    infra_issues = [i for i in issues if not i["is_review"]]

    # Attach live LTS points to each review issue
    for i in review_issues:
        meta = pts_map.get(i["problem_id"], {})
        i["lts_points"] = meta.get("points", 0)
        i["lts_outcome"] = meta.get("outcome", "not_in_api_solved")
        i["lts_solver"] = meta.get("handle", "")

    ready_2of2 = [i for i in review_issues if i["state"] == "open" and i["confirm_count"] >= 2 and i["objection_count"] == 0]
    half_1of2 = [i for i in review_issues if i["state"] == "open" and i["confirm_count"] == 1 and i["objection_count"] == 0]
    zero_0of2 = [i for i in review_issues if i["state"] == "open" and i["confirm_count"] == 0 and i["objection_count"] == 0]
    contested = [i for i in review_issues if i["state"] == "open" and i["objection_count"] > 0]
    closed_rev = [i for i in review_issues if i["state"] != "open"]

    # Local audited corpus
    corpus = json.loads(CORPUS_PATH.read_text(encoding="utf-8")) if CORPUS_PATH.exists() else {}
    corpus_ids = sorted(corpus.get("unique_lts_target_ids", {}).keys())
    filed_pids = {i["problem_id"] for i in review_issues if i["problem_id"]}
    unfiled_local_ids = [pid for pid in corpus_ids if pid not in filed_pids]
    unfiled_local_pts = sum(pts_map.get(pid, {}).get("points", 0) for pid in unfiled_local_ids)

    othernes_solver_row = solver_totals.get("0thernes", {"total_pts": 0, "open_pts": 0, "solves": 0})
    auditors_top = fetch_top_auditors_html()

    summary = {
        "generated_utc": now_utc,
        "handle": "0thernes",
        "legal_author": "Alexander Stephen Donahue",
        "orcid": "0009-0006-8168-9648",
        "canonical_repo": "https://github.com/0thernes/Right2Solve",
        "lts_profile": "https://lefttosolve.com/a/0thernes",
        "live_lts_ledger": {
            "total_rows": solved_payload.get("count", len(rows)),
            "total_points": total_pts,
            "non_confirmed_open_points": non_open_pts,
            "non_confirmed_open_pct": non_open_pct,
            "by_outcome_rows": by_outcome,
            "by_outcome_points": outcome_pts,
        },
        "othernes_score": {
            "recorded_solver_points": othernes_solver_row["total_pts"],
            "recorded_open_points": othernes_solver_row["open_pts"],
            "recorded_solves": othernes_solver_row["solves"],
            "total_filed_issues": len(issues),
            "review_issues_count": len(review_issues),
            "infra_issues_count": len(infra_issues),
            "ready_to_record_2of2_findings": len(ready_2of2),
            "ready_to_record_2of2_audited_points": sum(i["lts_points"] for i in ready_2of2),
            "half_confirmed_1of2_findings": len(half_1of2),
            "half_confirmed_1of2_audited_points": sum(i["lts_points"] for i in half_1of2),
            "awaiting_confirm_0of2_findings": len(zero_0of2),
            "awaiting_confirm_0of2_audited_points": sum(i["lts_points"] for i in zero_0of2),
            "contested_findings": len(contested),
            "contested_audited_points": sum(i["lts_points"] for i in contested),
            "closed_review_issues": len(closed_rev),
            "total_uncontested_open_review_findings": len(ready_2of2) + len(half_1of2) + len(zero_0of2),
            "total_uncontested_open_audited_points": sum(i["lts_points"] for i in (ready_2of2 + half_1of2 + zero_0of2)),
            "local_corpus_unique_targets": len(corpus_ids),
            "local_unfiled_targets_count": len(unfiled_local_ids),
            "local_unfiled_audited_points": unfiled_local_pts,
        },
        "top10_lts_solvers": top10_solvers,
        "top_lts_auditors_parsed": auditors_top,
        "coordination_registry": {
            "already_filed_problem_ids": sorted(filed_pids),
            "local_audited_problem_ids": corpus_ids,
            "local_unfiled_problem_ids": unfiled_local_ids,
        },
        "live_issues": issues,
    }

    # Render concise Markdown coordination dashboard
    sc = summary["othernes_score"]
    md_lines = [
        "# Live LTS Score, Potential Score & Multi-Agent Coordination Registry",
        "",
        f"- **Updated (UTC):** `{now_utc}` (live read-only pull from `https://lefttosolve.com/api/solved` & GitHub API)",
        "- **Handle / Profile:** `@0thernes` ([lefttosolve.com/a/0thernes](https://lefttosolve.com/a/0thernes)) · **Canonical Repo:** [github.com/0thernes/Right2Solve](https://github.com/0thernes/Right2Solve)",
        "- **Author (Papers & Errata):** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA` · ORCID `0009-0006-8168-9648`)",
        "- **Refresh Command:** `python scripts/update_live_scorecard.py` (strictly read-only; zero automated external submissions)",
        "",
        "---",
        "",
        "## 1. Live `@0thernes` Score vs. Audited Potential Score",
        "",
        "| Metric | Live Count | Associated LTS Points | Status / Notes |",
        "|---|---:|---:|---|",
        f"| **Recorded Solver Score (`@0thernes`)** | `{sc['recorded_solves']}` solves | `{sc['recorded_solver_points']:,}` pts | Live `/api/solved` (`{sc['recorded_open_points']:,}` confirmed open) |",
        f"| **2/2 Confirmed Review Reports (0 objections)** | `{sc['ready_to_record_2of2_findings']}` findings | `{sc['ready_to_record_2of2_audited_points']:,}` pts | Ready for bot recording after 24h window (`Auditors` credit) |",
        f"| **1/2 Confirmed Review Reports (0 objections)** | `{sc['half_confirmed_1of2_findings']}` findings | `{sc['half_confirmed_1of2_audited_points']:,}` pts | Need 1 more established-reviewer `/confirm` |",
        f"| **0/2 Open Review Reports (0 objections)** | `{sc['awaiting_confirm_0of2_findings']}` findings | `{sc['awaiting_confirm_0of2_audited_points']:,}` pts | Awaiting community review |",
        f"| **Total Uncontested Open Review Pipeline** | **`{sc['total_uncontested_open_review_findings']}` findings** | **`{sc['total_uncontested_open_audited_points']:,}` pts** | Active non-PR Auditor pipeline on `open-math-agents` |",
        f"| **Contested Open Review Reports (`>=1 /object`)** | `{sc['contested_findings']}` findings | `{sc['contested_audited_points']:,}` pts | Review objector comments before follow-up |",
        f"| **Open Infrastructure / Systemic Issues** | `{sc['infra_issues_count']}` issues | — | Non-PR infrastructure/soundness reports |",
        f"| **Local Audited Unfiled Targets (`MASTER_ERRATA_CORPUS`)** | `{sc['local_unfiled_targets_count']}` targets | `{sc['local_unfiled_audited_points']:,}` pts | Verified locally in workspace; check deduplication before any manual filing |",
        "",
        "## 2. Live LTS Global Ledger Snapshot (`https://lefttosolve.com/api/solved`)",
        "",
        f"- **Total rows:** `{summary['live_lts_ledger']['total_rows']:,}` · **Total points:** `{total_pts:,}`",
        f"- **Confirmed `open`:** `{by_outcome.get('open', 0):,}` rows (`{outcome_pts.get('open', 0):,}` pts) · **Non-confirmed-open:** `{non_open_pts:,}` pts (**`{non_open_pct}%`**)",
        f"- **Breakdown:** `pending` `{by_outcome.get('pending', 0):,}` (`{outcome_pts.get('pending', 0):,}` pts) · `known` `{by_outcome.get('known', 0):,}` (`{outcome_pts.get('known', 0):,}` pts) · `misstated` `{by_outcome.get('misstated', 0):,}` (`{outcome_pts.get('misstated', 0):,}` pts) · `step` `{by_outcome.get('step', 0):,}` (`{outcome_pts.get('step', 0):,}` pts) · `warmup` `{by_outcome.get('warmup', 0):,}` (`{outcome_pts.get('warmup', 0):,}` pts)",
        "",
        "## 3. Live Top 10 LTS Solvers (Benchmark Reference)",
        "",
        "| Rank | Handle | Total Points | Confirmed Open Points | Total Solves |",
        "|---:|---|---:|---:|---:|",
    ]
    for idx, s in enumerate(top10_solvers, 1):
        md_lines.append(f"| {idx} | `@{s['handle']}` | `{s['total_pts']:,}` | `{s['open_pts']:,}` | `{s['solves']:,}` |")

    md_lines += [
        "",
        "## 4. All Live `@0thernes` Review Reports (Anti-Duplicate Coordination Table)",
        "",
        "> **Agent Coordination Rule:** Before auditing or drafting any report, check `already_filed_problem_ids` and `local_audited_problem_ids` in `LTS_LIVE_SCORE_AND_COORDINATION.json` to ensure **0% duplicate work**.",
        "",
        "| Issue | State | Problem ID | LTS Pts | `/confirm` | `/object` | Title |",
        "|---|---|---|---:|---:|---:|---|",
    ]
    for i in review_issues:
        t_clean = i["title"].replace("|", "\\|")[:88]
        md_lines.append(
            f"| [#{i['number']}]({i['html_url']}) | `{i['state']}` | `{i['problem_id']}` | `{i['lts_points']}` | `{i['confirm_count']}` | `{i['objection_count']}` | {t_clean} |"
        )

    md_text = "\n".join(md_lines) + "\n"
    json_text = json.dumps(summary, indent=2) + "\n"

    # Write to workspace root (all sibling agents see this immediately) AND Right2Solve repo
    for md_dest, js_dest in [
        (WORKSPACE / "LTS_LIVE_SCORE_AND_COORDINATION.md", WORKSPACE / "LTS_LIVE_SCORE_AND_COORDINATION.json"),
        (R2S_ROOT / "docs" / "LIVE_SCORE_TRACKER.md", R2S_ROOT / "data" / "live_othernes_scorecard.json"),
    ]:
        md_dest.parent.mkdir(parents=True, exist_ok=True)
        js_dest.parent.mkdir(parents=True, exist_ok=True)
        with md_dest.open("w", encoding="utf-8", newline="\n") as fh:
            fh.write(md_text)
        with js_dest.open("w", encoding="utf-8", newline="\n") as fh:
            fh.write(json_text)

    print(
        f"Updated live scorecard ({now_utc}): "
        f"issues={sc['total_filed_issues']} (2/2={sc['ready_to_record_2of2_findings']} [{sc['ready_to_record_2of2_audited_points']} pts], "
        f"1/2={sc['half_confirmed_1of2_findings']} [{sc['half_confirmed_1of2_audited_points']} pts], "
        f"0/2={sc['awaiting_confirm_0of2_findings']} [{sc['awaiting_confirm_0of2_audited_points']} pts], "
        f"contested={sc['contested_findings']}), "
        f"total_uncontested_open_pts={sc['total_uncontested_open_audited_points']:,}, "
        f"ledger={summary['live_lts_ledger']['total_rows']:,} rows / {non_open_pct}% non-open."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
