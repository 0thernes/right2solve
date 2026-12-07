#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Quickstart inspection script printing verified receipts from all 6 Lean kernels,
9 polyglot/quantum stacks, and the compiled AMS-LaTeX monograph.
"""
from __future__ import annotations

import json
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent


def main() -> None:
    snap = json.loads((ROOT / "data" / "lts_2026_12_07_snapshot" / "lts_forensic_snapshot.json").read_text(encoding="utf-8"))
    lean_rep = json.loads((ROOT / "data" / "verification" / "six_kernel_report.json").read_text(encoding="utf-8"))
    poly_rep = json.loads((ROOT / "results" / "polyglot_stack_report.json").read_text(encoding="utf-8"))
    paper_rep = json.loads((ROOT / "results" / "paper_build_report.json").read_text(encoding="utf-8"))

    print("=== lts-epistemic-collapse-frontier (v1.0.0) Quickstart Summary ===")
    print(f"Pinned LTS Commit : {snap['upstream_commit']} ({snap['snapshot_utc']})")
    print(f"Ledger Conservation: {snap['ledger_42934_conservation']['total_rows']:,} rows / {snap['ledger_42934_conservation']['total_points']:,} pts ({snap['ledger_42934_conservation']['non_confirmed_open_pct']}% non-confirmed-open)")
    print(f"Pending arxiv-*   : {snap['pending_arxiv_farming_census']['still_unreviewed_pending_arxiv_count']:,} proofs ({snap['pending_arxiv_farming_census']['still_unreviewed_pending_arxiv_points']:,} pts)")
    print(f"6 Lean Kernels    : all_passed={lean_rep['all_six_kernels_passed']} | theorems={lean_rep['axiom_audit']['theorems_audited']} | Classical.choice={lean_rep['axiom_audit']['classical_choice_count']} | tamper_rejected={lean_rep['negative_tamper_gates']['all_rejected']}")
    print(f"9 Polyglot Stacks : all_passed={poly_rep['all_engines_passed']} | FNV-1a64={poly_rep['differential_consensus']['shared_fnv1a64_digest']}")
    print(f"AMS-LaTeX Paper   : ok={paper_rep['ok']} | pdf_bytes={paper_rep['pdf_bytes']:,} | overfull_pt={paper_rep['max_overfull_pt']} | arxiv_clean_room={paper_rep['arxiv_clean_room_compile_ok']}")


if __name__ == "__main__":
    main()
