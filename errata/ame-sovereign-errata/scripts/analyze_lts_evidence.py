#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Freeze reproducible, commit-pinned three-site LTS forensic audit metrics.

Reads the read-only local evidence mirror (`../_lts_mirror/`) captured from
`lefttosolve.com`, `wiki.lefttosolve.com`, and `github.com/lefttosolve2/open-math-agents`,
and writes `data/lts_audit_metrics.json`. Every count is directly computed from disk
(zero fabricated or hardcoded metrics).
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MIRROR = ROOT.parent / "_lts_mirror"
OMA = MIRROR / "open-math-agents"
WEB = MIRROR / "web"
OUT = ROOT / "data" / "lts_audit_metrics.json"


def git_head_info(repo: Path) -> dict:
    if not (repo / ".git").exists():
        return {"present": False}
    sha = subprocess.check_output(
        ["git", "-C", str(repo), "rev-parse", "HEAD"], text=True
    ).strip()
    date = subprocess.check_output(
        ["git", "-C", str(repo), "show", "-s", "--format=%cI", "HEAD"], text=True
    ).strip()
    return {"present": True, "commit_sha": sha, "commit_date": date}


def main() -> int:
    if not MIRROR.exists():
        print(f"ERROR: read-only mirror not found at {MIRROR}", file=sys.stderr)
        return 1

    oma_git = git_head_info(OMA)

    # 1. Analyze content/open_review.json
    review_counts: dict[str, int] = {}
    review_path = OMA / "content" / "open_review.json"
    reviewed_targets: dict[str, dict] = {}
    if review_path.exists():
        raw = json.loads(review_path.read_text(encoding="utf-8"))
        if isinstance(raw, dict):
            for bucket in ("confirmed", "flagged", "known"):
                sub = raw.get(bucket, {})
                if isinstance(sub, dict):
                    review_counts[bucket] = len(sub)
                    for k, v in sub.items():
                        if any(tok in k.lower() for tok in ("107437", "298064", "357127", "331165", "217457", "463783")):
                            reviewed_targets[k] = {
                                "status": bucket,
                                "date": v.get("date") if isinstance(v, dict) else None,
                                "pr": v.get("pr") if isinstance(v, dict) else None,
                                "note_excerpt": (v.get("note", "")[:240] if isinstance(v, dict) else ""),
                            }

    # 2. Analyze FULL git tree of HEAD (handles sparse checkouts accurately!)
    tree_files: list[str] = []
    if (OMA / ".git").exists():
        tree_out = subprocess.check_output(
            ["git", "-C", str(OMA), "ls-tree", "-r", "--name-only", "HEAD"],
            text=True, encoding="utf-8", errors="replace",
        )
        tree_files = [ln.strip() for ln in tree_out.splitlines() if ln.strip()]

    proof_tree_files = [f for f in tree_files if f.startswith("proofs/") and f.endswith(".lean")]
    red_tree_files = [f for f in tree_files if f.startswith("reductions/") and f.endswith(".lean")]
    stmt_tree_files = [f for f in tree_files if f.startswith("statements/") and f.endswith(".lean")]

    # Placeholders catalog (`data/placeholders.json`)
    ph_path = OMA / "data" / "placeholders.json"
    placeholders_catalog_count = 0
    if ph_path.exists():
        ph_raw = json.loads(ph_path.read_text(encoding="utf-8"))
        if isinstance(ph_raw, dict):
            placeholders_catalog_count = len(ph_raw.get("placeholders", ph_raw))
        elif isinstance(ph_raw, list):
            placeholders_catalog_count = len(ph_raw)

    # Local checked-out proofs/ directory scan for OMA.answer
    proofs_dir = OMA / "proofs"
    proof_files = sorted(proofs_dir.rglob("*.lean")) if proofs_dir.exists() else []
    placeholder_checked_out = sum(
        1 for pf in proof_files if "OMA.answer" in pf.read_text(encoding="utf-8", errors="replace")
    )

    # 3. Analyze FULL reductions/ tree depth distribution & OpenQuantumProblem35 status
    depth_hist: Counter[int] = Counter()
    max_depth = 0
    deepest_examples: list[dict] = []
    oqp35_steps: dict[str, dict] = {}

    for rel in red_tree_files:
        name = Path(rel).name
        r_tags = re.findall(r"\.R\d+", name)
        depth = len(r_tags)
        if depth == 0:
            depth = len(re.findall(r"(?:^|[./])R\d+", rel))
        depth_hist[depth] += 1
        if depth > max_depth:
            max_depth = depth
        if depth >= 20:
            deepest_examples.append({"file": rel, "depth": depth})

        if "OpenQuantumProblem35" in rel:
            full_p = OMA / rel
            oqp35_steps[rel] = {
                "checked_out": full_p.exists(),
                "size_bytes": full_p.stat().st_size if full_p.exists() else None,
            }

    deepest_examples.sort(key=lambda x: (-x["depth"], x["file"]))

    # 4. OpenQuantumProblem35 H2 solved vs unsolved in FULL git tree
    oqp35_proofs = sorted(f for f in proof_tree_files if "OpenQuantumProblem35" in f or "ame_" in f)
    oqp35_h2_files = sorted(f for f in tree_files if "OpenQuantumProblem35" in f and "H2" in f)

    # 5. Attribution & web evidence snapshots
    attribution_path = MIRROR / "errata_attribution.json"
    attribution = json.loads(attribution_path.read_text(encoding="utf-8")) if attribution_path.exists() else {}

    web_metrics: dict = {}
    if WEB.exists():
        for wf in sorted(WEB.iterdir()):
            if wf.is_file():
                web_metrics[wf.name] = {"size_bytes": wf.stat().st_size}
        api_solved = WEB / "api_solved.json"
        if api_solved.exists():
            raw_bytes = api_solved.read_bytes()
            valid_json = True
            try:
                json.loads(raw_bytes.decode("utf-8"))
            except Exception:
                valid_json = False
            web_metrics["api_solved.json"]["valid_json"] = valid_json
            web_metrics["api_solved.json"]["tail_preview"] = raw_bytes[-64:].decode("utf-8", errors="replace")

    metrics = {
        "oma_git": oma_git,
        "open_review_counts": review_counts,
        "open_review_total": sum(review_counts.values()),
        "reviewed_errata_targets": reviewed_targets,
        "proof_files_git_tree_total": len(proof_tree_files),
        "statement_files_git_tree_total": len(stmt_tree_files),
        "proof_files_checked_out": len(proof_files),
        "oma_answer_placeholder_checked_out": placeholder_checked_out,
        "placeholders_catalog_total": placeholders_catalog_count,
        "reduction_files_total": len(red_tree_files),
        "reduction_max_depth": max_depth,
        "reduction_depth_histogram": {str(k): v for k, v in sorted(depth_hist.items())},
        "deepest_reductions_top10": deepest_examples[:10],
        "oqp35_reduction_files": oqp35_steps,
        "oqp35_proof_files": oqp35_proofs,
        "oqp35_h2_files": oqp35_h2_files,
        "web_snapshots": web_metrics,
        "attribution_target_count": len(attribution) if isinstance(attribution, (dict, list)) else 0,
    }

    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(metrics, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "oma_commit": oma_git.get("commit_sha"),
        "open_review_counts": review_counts,
        "proof_files_git_tree_total": len(proof_tree_files),
        "statement_files_git_tree_total": len(stmt_tree_files),
        "placeholders_catalog_total": placeholders_catalog_count,
        "reduction_files_total": len(red_tree_files),
        "reduction_max_depth": max_depth,
    }))
    return 0


if __name__ == "__main__":
    sys.exit(main())
