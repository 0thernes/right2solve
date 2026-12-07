#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verify zero drift between lean/AXIOMS_VERBATIM.txt, six_kernel_report.json,
polyglot_stack_report.json, paper_build_report.json, and README.md.
"""
from __future__ import annotations

import json
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent


def main() -> int:
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    axioms_txt = (ROOT / "lean" / "AXIOMS_VERBATIM.txt").read_text(encoding="utf-8")
    six = json.loads((ROOT / "data" / "verification" / "six_kernel_report.json").read_text(encoding="utf-8"))
    poly = json.loads((ROOT / "results" / "polyglot_stack_report.json").read_text(encoding="utf-8"))
    paper = json.loads((ROOT / "results" / "paper_build_report.json").read_text(encoding="utf-8"))

    assert "Classical.choice" not in axioms_txt, "Classical.choice detected in AXIOMS_VERBATIM.txt!"
    assert "sorryAx" not in axioms_txt, "sorryAx detected in AXIOMS_VERBATIM.txt!"
    assert "Lean.ofReduceBool" not in axioms_txt, "Lean.ofReduceBool detected in AXIOMS_VERBATIM.txt!"

    n_thm = six["axiom_audit"]["theorems_audited"]
    n_zero = six["axiom_audit"]["zero_axiom_count"]
    digest = poly["differential_consensus"]["shared_fnv1a64_digest"]

    assert f"{n_thm} / {n_thm}" in readme or f"**{n_thm} / {n_thm}**" in readme, f"README missing theorem count {n_thm}"
    assert f"{n_zero} zero-axiom" in readme, f"README missing zero-axiom count {n_zero}"
    assert digest in readme, f"README missing consensus digest {digest}"
    assert paper["ok"] and paper["overfull_hbox_count"] == 0, "Paper build not clean!"
    assert "0thernes LLC" not in readme, "Forbidden legal string '0thernes LLC' in README.md!"

    print(f"OK: README, AXIOMS_VERBATIM ({n_thm} theorems, 0 Classical.choice), FNV-1a64 ({digest}), and PDF (0.00 pt hboxes) are 100% synchronized.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
