# Measured Verification & Payload Benchmarks (`docs/benchmarks.md`)

All figures below come directly from executed runs on the current repository tree (`results/*.json`, `data/web_forensics_baseline.json`, and `paper/main.tex` Table 9).

## 1. Pillar I — `/api/*` Payload Budgets (Measured Against `next start`, `LTS_PROBE_DISABLED=1`)

| Endpoint | Budget (`A37`) | Measured Payload | Status |
|---|---:|---:|---|
| `GET /api/health` | `< 1 KiB` | `112 B` (`0.1 KiB`) | PASS |
| `GET /api/scorecard` | `< 45 KiB` | `28,609 B` (`27.9 KiB`) | PASS |
| `GET /api/solvers?page=1&limit=50` | `< 25 KiB/pg` | `9,658 B` (`9.4 KiB`) | PASS |
| `GET /api/solvers?view=scatter` | `< 45 KiB` gz | `13.3 KiB` gz-9 (`13,571 B`) | PASS |
| `GET /api/audit` | `< 55 KiB` | `28,319 B` (`27.7 KiB`) | PASS |
| `GET /api/explorer` | `< 65 KiB` | `47,063 B` (`46.0 KiB`) | PASS |
| `GET /api/live-delta` | `< 15 KiB` | `583 B` (`0.6 KiB`) | PASS |
| `GET /api/web-forensics` | `< 25 KiB` | `5,454 B` (`5.3 KiB`) | PASS |

## 2. Pillar II — Causality-Quandle $S_4$ Tower Six-Kernel & Nine-Engine Timings

Measured in `errata/causality-quandle-s4-tower/results/six_kernels_report.json` and `all_oracles_summary.json`:

| Verifier / Engine | Measured Time (s) | Budget (s) | Status |
|---|---:|---:|---|
| `lean 4.35.0 --wfail` (12 proof files, 60 theorems) | `1.786` | `30.0` | PASS |
| `VerifyAxioms.lean` (`0` `Classical.choice`, `[propext, Quot.sound]`) | `64.465` | `120.0` | PASS |
| `leanchecker --fresh LtsCausality.All` | `208.874` | `360.0` | PASS |
| `leanchecker-paranoid --fresh LtsCausality.All` | `188.550` | `360.0` | PASS |
| `con-leche --verified` (`2,478` decls, `15.32 MB` NDJSON) | `4.194` | `30.0` | PASS |
| `con-ron --verified` (`2,478` decls) | `2.421` | `30.0` | PASS |
| `nanoda_bin` (`unpermitted_axiom_hard_error: true`, `2,731` decls) | `8.475` | `30.0` | PASS |
| Safe Rust (`#![forbid(unsafe_code)]`, `D_1..D_30`, $S_4$, $\mathrm{SL}(2,3)$, $A_5$, Skewes $10^4$) | `0.747` | `30.0` | PASS |
| Zig 0.17.1 (`-O ReleaseFast`) | `0.137` | `45.0` | PASS |
| ISO C11 + x86-64 NASM ASM (`6/6` surgical mutants killed) | `0.076` (`7.565` mut) | `20.0` | PASS |
| C++20 (`-std=c++20 -O3`, 14-group derived-series census) | `0.126` | `15.0` | PASS |
| Eshkol (`eshkol-run -r` native JIT) | `0.337` | `10.0` | PASS |
| Python exact reference | `0.771` | `10.0` | PASS |
| Classical companions* (Moonlab WASM, QGTL, QRNG `100k` trials) | `0.220` / `0.107` / `0.631` | `10.0` ea. | PASS |

*Strictly classical CPU diagnostics outside the Lean 4.35.0 proof trust base.
