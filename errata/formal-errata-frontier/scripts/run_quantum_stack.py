#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Run the complete Tsotchke Quantum Verification Suite:
  1. Moonlab WASM live replay (`scripts/replay_moonlab_wasm.mjs` -> `results/moonlab_receipt.json`)
  2. QGTL C differential geometry (`stack/errata_qgtl.c` linked with unmodified MIT QGTL -> `results/qgtl_receipt.json`)
  3. Pre-registered 64-batch paired QRNG vs xorshift64* statistical control (`stack/errata_qrng.c` -> `results/qrng_statistical_report.json`)
"""
from __future__ import annotations

import json
import math
import os
import random
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"
RESULTS.mkdir(parents=True, exist_ok=True)


def run_cmd(label: str, cmd: list[str], cwd: Path) -> tuple[float, str]:
    t0 = time.perf_counter()
    p = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True)
    dt = time.perf_counter() - t0
    if p.returncode != 0:
        raise RuntimeError(
            f"[{label}] FAILED (rc={p.returncode})\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}"
        )
    return dt, p.stdout


def cliffs_delta(xs: list[float], ys: list[float]) -> float:
    gt = sum(1 for x in xs for y in ys if x > y)
    lt = sum(1 for x in xs for y in ys if x < y)
    return (gt - lt) / (len(xs) * len(ys))


def paired_permutation_p(diffs: list[float], n_perm: int = 10_000, seed: int = 20261206) -> float:
    rng = random.Random(seed)
    obs = abs(sum(diffs) / len(diffs))
    ge = 0
    for _ in range(n_perm):
        s = sum(d if rng.getrandbits(1) else -d for d in diffs) / len(diffs)
        if abs(s) >= obs - 1e-15:
            ge += 1
    return (ge + 1) / (n_perm + 1)


def bootstrap_mean_ci(diffs: list[float], n_boot: int = 10_000, seed: int = 20261207) -> tuple[float, float]:
    rng = random.Random(seed)
    n = len(diffs)
    means = []
    for _ in range(n_boot):
        s = sum(diffs[rng.randrange(n)] for _ in range(n)) / n
        means.append(s)
    means.sort()
    lo = means[int(0.025 * n_boot)]
    hi = means[int(0.975 * n_boot)]
    return lo, hi


def holm_bonferroni(pvals: list[float]) -> list[float]:
    m = len(pvals)
    indexed = sorted(enumerate(pvals), key=lambda kv: kv[1])
    adj = [0.0] * m
    running_max = 0.0
    for rank, (orig_i, p) in enumerate(indexed):
        val = min(1.0, (m - rank) * p)
        running_max = max(running_max, val)
        adj[orig_i] = running_max
    return adj


def main() -> None:
    # 1. Live Moonlab WASM Replay
    dt_ml, _ = run_cmd("moonlab_wasm", ["node", str(ROOT / "scripts" / "replay_moonlab_wasm.mjs")], ROOT)
    ml_data = json.loads((RESULTS / "moonlab_receipt.json").read_text(encoding="utf-8"))
    assert ml_data["status"] == "PASS"
    print(f"[1/3] Moonlab WASM live replay: PASS ({dt_ml:.2f}s)", flush=True)

    # 2. Live QGTL Fubini-Study Differential Geometry
    qgtl_bin = ROOT / "stack" / ("errata_qgtl.exe" if os.name == "nt" else "errata_qgtl")
    dt_qb, _ = run_cmd(
        "qgtl_build",
        [
            "zig", "cc", "-O3", "-std=c11",
            f"-I{ROOT / 'third_party' / 'qgtl' / 'include'}",
            f"-I{ROOT / 'third_party' / 'qgtl' / 'stub'}",
            str(ROOT / "stack" / "errata_qgtl.c"),
            str(ROOT / "third_party" / "qgtl" / "src" / "quantum_geometric" / "distributed" / "differential_geometry.c"),
            "-lm", "-o", str(qgtl_bin),
        ],
        ROOT,
    )
    dt_qr, qgtl_out = run_cmd("qgtl_run", [str(qgtl_bin)], ROOT)
    qgtl_data = json.loads(qgtl_out)
    assert qgtl_data["status"] == "PASS"
    (RESULTS / "qgtl_receipt.json").write_text(json.dumps(qgtl_data, indent=2) + "\n", encoding="utf-8")
    print(f"[2/3] Tsotchke QGTL Fubini-Study geometry: PASS (build {dt_qb:.2f}s, run {dt_qr:.2f}s)", flush=True)

    # 3. Pre-registered 64-Batch Paired QRNG vs xorshift64* Statistical Control
    qrng_bin = ROOT / "stack" / ("errata_qrng.exe" if os.name == "nt" else "errata_qrng")
    dt_rb, _ = run_cmd(
        "qrng_build",
        [
            "zig", "cc", "-O3", "-std=c11",
            "-Wall", "-Wextra", "-Werror",
            str(ROOT / "stack" / "errata_qrng.c"),
            "-o", str(qrng_bin),
        ],
        ROOT,
    )
    dt_rr, qrng_out = run_cmd("qrng_run", [str(qrng_bin)], ROOT)
    raw = json.loads(qrng_out)
    assert raw["status"] == "PASS"

    trials = raw["trials_per_batch"]
    q_rates = [c / trials for c in raw["qrng_coprime_counts"]]
    p_rates = [c / trials for c in raw["prng_coprime_counts"]]
    schanuel = 6.0 / (math.pi ** 2)

    diffs_qp = [q - p for q, p in zip(q_rates, p_rates)]
    diffs_qs = [q - schanuel for q in q_rates]
    diffs_ps = [p - schanuel for p in p_rates]

    p_qp = paired_permutation_p(diffs_qp, seed=20261206)
    p_qs = paired_permutation_p(diffs_qs, seed=20261207)
    p_ps = paired_permutation_p(diffs_ps, seed=20261208)
    p_adj = holm_bonferroni([p_qp, p_qs, p_ps])

    ci_lo, ci_hi = bootstrap_mean_ci(diffs_qp)
    cd = cliffs_delta(q_rates, p_rates)

    report = {
        "protocol": "docs/preregistration.md",
        "epistemic_label": "classical_prng_control_not_quantum_hardware",
        "kat_verified": raw["kat_verified"],
        "batches": raw["batches"],
        "trials_per_batch": trials,
        "total_trials_per_generator": raw["batches"] * trials,
        "theoretical_schanuel_density_6_over_pi_sq": round(schanuel, 10),
        "qrng_mean_rate": round(sum(q_rates) / len(q_rates), 8),
        "prng_mean_rate": round(sum(p_rates) / len(p_rates), 8),
        "mean_paired_diff_qrng_minus_prng": round(sum(diffs_qp) / len(diffs_qp), 8),
        "bootstrap_95ci_paired_diff": [round(ci_lo, 8), round(ci_hi, 8)],
        "cliffs_delta_qrng_vs_prng": round(cd, 6),
        "raw_permutation_p_values": {
            "qrng_vs_prng": round(p_qp, 6),
            "qrng_vs_schanuel": round(p_qs, 6),
            "prng_vs_schanuel": round(p_ps, 6),
        },
        "holm_bonferroni_adjusted_p_values": {
            "qrng_vs_prng": round(p_adj[0], 6),
            "qrng_vs_schanuel": round(p_adj[1], 6),
            "prng_vs_schanuel": round(p_adj[2], 6),
        },
        "null_equivalence_retained_alpha_0_05": all(p >= 0.05 for p in p_adj),
        "fo_stress_violations_qrng": raw["fo_stress_violations_qrng"],
        "fo_stress_violations_prng": raw["fo_stress_violations_prng"],
        "raw_batch_counts": {
            "qrng": raw["qrng_coprime_counts"],
            "prng": raw["prng_coprime_counts"],
        },
        "status": "PASS",
    }
    (RESULTS / "qrng_statistical_report.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    print(
        f"[3/3] Pre-registered 64-batch QRNG vs PRNG control: PASS "
        f"(build {dt_rb:.2f}s, run {dt_rr:.2f}s, q_mean={report['qrng_mean_rate']}, "
        f"p_mean={report['prng_mean_rate']}, holm_p={report['holm_bonferroni_adjusted_p_values']})",
        flush=True,
    )


if __name__ == "__main__":
    main()
