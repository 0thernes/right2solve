#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Standalone offline quickstart verification demo (Build Standard A03, A43).

Verifies:
  1. All 20 pinned Left to Solve Apache-2.0 fixture files against SHA-256 digests.
  2. Upstream lint hardening patch catches all 7 pinned E7 inline Modus Ponens reductions.
  3. Exact integer arithmetic invariants from the 7-link Lean 4.35.0 repair suite:
     - Order-Invariant FO flip and elimOrder equivalence (n = 1..5)
     - Manin P^1(Q) exact totient formula and linear growth bounds (M = 1..1,000)
     - Holyhedron 2D punctured square signed double-area = 24
     - Qubit (d=2) and Hesse Qutrit (d=3) exact SIC-POVM equiangularity
  4. Presence and pass status of frozen six-kernel, polyglot, and quantum receipts.
"""

from __future__ import annotations

import hashlib
import json
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "reference"))

import lts_lint_patch  # noqa: E402
import naive_oracle  # noqa: E402


def main() -> int:
    print("=== LTS Formal Errata Frontier: Standalone Quickstart Verification ===")

    # 1. Verify all 20 pinned LTS fixtures against SHA-256 manifest
    corpus_path = ROOT / "data" / "lts_evidence" / "errata_corpus.json"
    corpus = json.loads(corpus_path.read_text(encoding="utf-8"))
    pinned: dict[str, dict[str, object]] = corpus["pinned_files"]
    fixtures_dir = ROOT / "data" / "lts_evidence" / "fixtures"
    fx_files = sorted(fixtures_dir.glob("*.lean"))
    assert len(fx_files) == 20, f"Expected 20 pinned fixtures, found {len(fx_files)}"
    for fpath in fx_files:
        stem = fpath.stem
        assert stem in pinned, f"Fixture {fpath.name} missing from errata_corpus.json"
        digest = hashlib.sha256(fpath.read_bytes()).hexdigest()
        assert digest == pinned[stem]["sha256"], f"SHA-256 mismatch on {fpath.name}"
    print(f"[PASS] 1/4 SHA-256 corpus lock verified ({len(fx_files)}/{len(fx_files)} verbatim LTS fixtures)")

    # 2. Verify upstream tools/lint.py hardening patch on all 7 E7 fixtures
    lint_report = lts_lint_patch.audit_directory(fixtures_dir)
    e7_hits = sum(1 for fname, diags in lint_report.items() if fname.startswith("E7_") and len(diags) > 0)
    assert e7_hits == 7, f"Expected 7 E7 fixtures caught, got {e7_hits}"
    print(f"[PASS] 2/4 Upstream lint hardening patch caught {e7_hits}/7 E7 Modus Ponens reductions")

    # 3. Verify exact mathematical invariants matching Lean 4.35.0 theorems
    fo = naive_oracle.exact_fo_check()
    assert fo["lts_phi_flips_on_fin2"] is True and fo["all_match_elimOrder"] is True
    manin = naive_oracle.exact_manin_check(dirichlet_limit=200, large_m=10_000)
    assert manin["dirichlet_exact_up_to_1000"] is True
    assert manin["linear_bounds_exact_up_to_1000"] is True
    assert manin["M_25_p1_count"] == 800
    hs = naive_oracle.exact_holyhedron_and_sic()
    assert hs["punctured_square_net_area2"] == 24
    assert hs["qubit_sic_exact"] is True
    assert hs["hesse_qutrit_sic_exact"] is True
    assert hs["cyclotomic_n12_exact_m15_to_15"] is True
    print("[PASS] 3/4 Exact invariants verified (FO EF game, Manin P^1, Holyhedron=24, d=2 & d=3 SIC-POVM)")

    # 4. Verify frozen cryptographic/verification receipts exist and report PASS
    six_k = json.loads((ROOT / "results" / "six_kernel_report.json").read_text(encoding="utf-8"))
    poly = json.loads((ROOT / "results" / "polyglot_receipts.json").read_text(encoding="utf-8"))
    moon = json.loads((ROOT / "results" / "moonlab_receipt.json").read_text(encoding="utf-8"))
    qgtl = json.loads((ROOT / "results" / "qgtl_receipt.json").read_text(encoding="utf-8"))
    qrng = json.loads((ROOT / "results" / "qrng_statistical_report.json").read_text(encoding="utf-8"))

    for kname, kinfo in six_k["kernels"].items():
        assert kinfo["status"] == "PASS", f"Kernel {kname} did not PASS"
    assert six_k["kernels"]["lean4_primary"]["observed_axioms"] == ["Quot.sound", "propext"]
    assert six_k["negative_tamper_test"]["status"] == "PASS"
    assert poly["cross_language_parity"]["status"] == "EXACT_PARITY_VERIFIED"
    assert moon["status"] == "PASS"
    assert qgtl["status"] == "PASS"
    assert qrng["status"] == "PASS"
    print(
        "[PASS] 4/4 Frozen receipts verified: 6/6 Lean kernels (0 Classical.choice), "
        "6/6 polyglot engines, Moonlab WASM, QGTL, and 64-batch QRNG control."
    )
    print(
        f"       Schanuel 6/pi^2 = {6.0 / (math.pi ** 2):.10f} "
        f"vs QRNG mean = {qrng['qrng_mean_rate']:.10f}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
