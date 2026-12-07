#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Compile and execute ALL 6 independent polyglot verification engines + LTS lint patch,
assert 100% cross-language exact mathematical parity, and emit `results/polyglot_receipts.json`.

Engines verified:
  1. Safe Rust (`#![forbid(unsafe_code)]`, Lean lexer/scanner + SHA-256 + Manin + topologies + SIC)
  2. Zig 0.17.1 (exhaustive Order-Invariant FO n=2..6 + Manin + Hesse SIC)
  3. ISO C11 + hand-written x86-64 GAS Assembly (`gcd_u64_asm`, `orient2d_i64_asm` + 100k parity)
  4. C++20 (Order-Invariant FO + cyclotomic n=12 + Cauchy-Schwarz purity 10k trials)
  5. Eshkol (`eshkol-run`, exact integer verifier for SIC, Manin, Holyhedron, cyclotomic)
  6. Exact Python reference oracle (`reference/naive_oracle.py`) + `scripts/lts_lint_patch.py`
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"
RESULTS.mkdir(parents=True, exist_ok=True)


def find_eshkol() -> str:
    env_bin = os.environ.get("ESHKOL_RUN_BIN", "").strip()
    if env_bin and Path(env_bin).exists():
        return env_bin
    on_path = shutil.which("eshkol-run")
    if on_path:
        return on_path
    raise FileNotFoundError("eshkol-run binary not found; set ESHKOL_RUN_BIN or add eshkol-run to PATH")


def run_cmd(label: str, cmd: list[str], cwd: Path) -> tuple[float, str]:
    t0 = time.perf_counter()
    p = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True)
    dt = time.perf_counter() - t0
    if p.returncode != 0:
        raise RuntimeError(
            f"[{label}] FAILED (rc={p.returncode})\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}"
        )
    return dt, p.stdout


def main() -> None:
    receipts: dict[str, object] = {}

    # 1. Safe Rust
    rust_dir = ROOT / "rust"
    dt_rb, _ = run_cmd("rust_build", ["cargo", "build", "--release", "--offline"], rust_dir)
    rust_bin = rust_dir / "target" / "release" / ("lts-errata-sentinel.exe" if os.name == "nt" else "lts-errata-sentinel")
    dt_rr, rust_out = run_cmd(
        "rust_run",
        [str(rust_bin), str(ROOT / "data" / "lts_evidence" / "fixtures")],
        ROOT,
    )
    rust_data = json.loads(rust_out)
    receipts["rust"] = {
        "build_seconds": round(dt_rb, 2),
        "run_seconds": round(dt_rr, 2),
        "output": rust_data,
    }
    print(f"[1/6] Safe Rust (`#![forbid(unsafe_code)]`): PASS (build {dt_rb:.2f}s, run {dt_rr:.2f}s)", flush=True)

    # 2. Zig 0.17.1
    zig_dir = ROOT / "zig"
    zig_bin = zig_dir / ("lts_zig_oracle.exe" if os.name == "nt" else "lts_zig_oracle")
    dt_zb, _ = run_cmd(
        "zig_build",
        ["zig", "build-exe", "src/main.zig", "-OReleaseFast", f"-femit-bin={zig_bin}"],
        zig_dir,
    )
    dt_zr, zig_out = run_cmd("zig_run", [str(zig_bin)], zig_dir)
    zig_data = json.loads(zig_out)
    receipts["zig"] = {
        "build_seconds": round(dt_zb, 2),
        "run_seconds": round(dt_zr, 2),
        "output": zig_data,
    }
    print(f"[2/6] Zig 0.17.1: PASS (build {dt_zb:.2f}s, run {dt_zr:.2f}s)", flush=True)

    # 3. ISO C11 + x86-64 GAS Assembly (compiled strictly via zig cc)
    c_bin = ROOT / "c" / ("errata_engine.exe" if os.name == "nt" else "errata_engine")
    dt_cb, _ = run_cmd(
        "c_asm_build",
        [
            "zig", "cc", "-O3", "-std=c11",
            "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wconversion", "-Wshadow",
            str(ROOT / "c" / "errata_engine.c"),
            str(ROOT / "asm" / "errata_kernels.S"),
            "-o", str(c_bin),
        ],
        ROOT,
    )
    dt_cr, c_out = run_cmd("c_asm_run", [str(c_bin)], ROOT)
    c_data = json.loads(c_out)
    receipts["c11_x86_64_asm"] = {
        "build_seconds": round(dt_cb, 2),
        "run_seconds": round(dt_cr, 2),
        "output": c_data,
    }
    print(f"[3/6] ISO C11 + x86-64 GAS Assembly: PASS (build {dt_cb:.2f}s, run {dt_cr:.2f}s)", flush=True)

    # 4. C++20
    cpp_bin = ROOT / "cpp" / ("fo_model_checker.exe" if os.name == "nt" else "fo_model_checker")
    dt_cppb, _ = run_cmd(
        "cpp20_build",
        [
            "zig", "c++", "-O3", "-std=c++20",
            "-Wall", "-Wextra", "-Werror",
            str(ROOT / "cpp" / "fo_model_checker.cpp"),
            "-o", str(cpp_bin),
        ],
        ROOT,
    )
    dt_cppr, cpp_out = run_cmd("cpp20_run", [str(cpp_bin)], ROOT)
    cpp_data = json.loads(cpp_out)
    receipts["cpp20"] = {
        "build_seconds": round(dt_cppb, 2),
        "run_seconds": round(dt_cppr, 2),
        "output": cpp_data,
    }
    print(f"[4/6] C++20: PASS (build {dt_cppb:.2f}s, run {dt_cppr:.2f}s)", flush=True)

    # 5. Eshkol
    eshkol_bin = find_eshkol()
    dt_er, eshkol_out = run_cmd("eshkol_run", [eshkol_bin, "-r", str(ROOT / "eshkol" / "errata_verify.esk")], ROOT)
    assert "ESHKOL-PASS" in eshkol_out, f"Eshkol failed:\n{eshkol_out}"
    eshkol_kv: dict[str, int] = {}
    for line in eshkol_out.splitlines():
        parts = line.strip().split()
        if len(parts) == 3 and parts[0] == "ESHKOL":
            eshkol_kv[parts[1]] = int(parts[2])
    receipts["eshkol"] = {
        "run_seconds": round(dt_er, 2),
        "parsed": eshkol_kv,
        "status": "ESHKOL-PASS",
    }
    print(f"[5/6] Eshkol (`eshkol-run`): PASS ({dt_er:.2f}s, parsed={eshkol_kv})", flush=True)

    # 6. Exact Python Reference Oracle + LTS Lint Patch
    dt_pr, py_out = run_cmd("python_oracle", [sys.executable, str(ROOT / "reference" / "naive_oracle.py")], ROOT)
    py_data = json.loads(py_out)
    dt_lr, lint_out = run_cmd("lts_lint_patch", [sys.executable, str(ROOT / "scripts" / "lts_lint_patch.py")], ROOT)
    lint_data = json.loads(lint_out)
    receipts["python_oracle"] = {"run_seconds": round(dt_pr, 2), "output": py_data}
    receipts["lts_lint_patch"] = {"run_seconds": round(dt_lr, 2), "fixture_diagnostics": lint_data}
    print(f"[6/6] Exact Python Oracle + LTS Lint Patch: PASS ({dt_pr:.2f}s + {dt_lr:.2f}s)", flush=True)

    # Cross-language exact parity assertions
    assert rust_data["manin"]["M_100000_p1_count"] == zig_data["manin"]["M_100000_p1_count"]
    assert rust_data["manin"]["M_100000_p1_count"] == py_data["manin"]["M_100000_p1_count"]
    assert rust_data["manin"]["M_100000_coprime_grid"] == zig_data["manin"]["M_100000_coprime_grid"]
    assert rust_data["manin"]["M_100000_coprime_grid"] == py_data["manin"]["M_100000_coprime_grid"]
    assert c_data["manin_M100_direct_coprime_grid"] == py_data["manin"]["M_100_direct_coprime_grid"]
    assert c_data["manin_M100_p1_count"] == py_data["manin"]["M_100_p1_count"]
    assert c_data["manin_M250_p1_count"] == py_data["manin"]["M_250_p1_count"]
    assert eshkol_kv["manin_p1_count_M25"] == py_data["manin"]["M_25_p1_count"]
    assert rust_data["finite_topologies"] == py_data["finite_topologies"]
    assert rust_data["finite_topologies"]["n1"]["total"] == 1
    assert rust_data["finite_topologies"]["n2"]["total"] == 4
    assert rust_data["finite_topologies"]["n3"]["total"] == 29
    assert rust_data["finite_topologies"]["n4"]["total"] == 355
    for k in ("n1", "n2", "n3", "n4"):
        assert rust_data["finite_topologies"][k]["t1"] == 1
        assert rust_data["finite_topologies"][k]["all_t1_discrete"] is True
        assert rust_data["finite_topologies"][k]["connected_t1"] == (1 if k == "n1" else 0)
    assert c_data["asm_gcd_parity"] is True and c_data["asm_orient2d_parity"] is True
    assert c_data["holyhedron_net_area2"] == 24 and rust_data["holyhedron_and_sic"]["punctured_square_net_area2"] == 24
    assert rust_data["holyhedron_and_sic"]["hesse_qutrit_sic_exact"] is True
    assert zig_data["hesse_qutrit_sic_exact"] is True
    assert eshkol_kv["hesse_qutrit_sic_d3"] == 1
    assert cpp_data["cyclotomic_n12_exact_m15_to_15"] is True
    assert cpp_data["fo_lts_phi_non_invariant"] is True
    assert zig_data["order_invariant_fo"]["lts_phi_flips_on_fin2"] is True
    assert rust_data["fixtures_scanned"] == 20

    # Verify Rust SHA-256 hashes match errata_corpus.json for all 20 pinned fixtures!
    corpus = json.loads((ROOT / "data" / "lts_evidence" / "errata_corpus.json").read_text(encoding="utf-8"))
    pinned = corpus["pinned_files"]
    verified_hashes = 0
    for fx in rust_data["fixtures"]:
        stem = Path(fx["name"]).stem
        assert stem in pinned, f"Fixture {fx['name']} missing from errata_corpus.json pinned_files"
        assert fx["sha256"] == pinned[stem]["sha256"], (
            f"SHA-256 mismatch for {fx['name']}: rust={fx['sha256']} vs corpus={pinned[stem]['sha256']}"
        )
        verified_hashes += 1
    assert verified_hashes == 20, f"Expected 20 verified fixture hashes, got {verified_hashes}"

    # Verify lint patch catches ALL 7 E7 Millennium/grand-challenge reduction fixtures!
    for e7_name in ("E7_abc.lean", "E7_bsd.lean", "E7_gb.lean", "E7_ns.lean", "E7_pnp.lean", "E7_rh.lean", "E7_ym.lean"):
        rule_ids = {d["rule_id"] for d in lint_data[e7_name]}
        assert "E7-BARE-MP" in rule_ids, f"Lint patch missed E7-BARE-MP on {e7_name}: {rule_ids}"

    receipts["cross_language_parity"] = {
        "status": "EXACT_PARITY_VERIFIED",
        "engines_count": 6,
        "M_100000_p1_count": py_data["manin"]["M_100000_p1_count"],
        "M_100000_coprime_grid": py_data["manin"]["M_100000_coprime_grid"],
        "finite_topologies_OEIS_A000798": [1, 4, 29, 355],
        "fixtures_sha256_verified": rust_data["fixtures_scanned"],
        "e7_millennium_bypasses_caught_by_patch": 7,
    }
    (RESULTS / "polyglot_receipts.json").write_text(json.dumps(receipts, indent=2) + "\n", encoding="utf-8")
    print("ALL 6 POLYGLOT ENGINES + UPSTREAM LINT PATCH ACHIEVED 100% EXACT PARITY!", flush=True)


if __name__ == "__main__":
    main()
