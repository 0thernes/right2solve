# Replication Guide (`REPLICATION.md`)

## Prerequisites (Verified Host Toolchains)
- **Lean 4.35.0 + 6 Kernels:** `leanprover/lean4:v4.35.0` (`lean`, `lake`, `leanchecker`, `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron`, `nanoda_bin`)
- **Rust:** `cargo` / `rustc` (edition 2021)
- **Zig (also provides ISO C11 / C++20 / x86-64 assembler via `zig cc` / `zig c++`):** `zig`
- **Node.js:** `node` (for vendored Moonlab WASM)
- **Python 3.11+ & `uv`:** for verification orchestrators, `pytest`, `hypothesis`, JSON Schema validation, and matplotlib figure generation
- **Tectonic:** `tectonic` (for AMS-LaTeX monograph & clean-room arXiv tarball verification)

## Step-by-Step Exact Replication
```powershell
# 1. Formal Verification: all 6 independent Lean 4.35.0 kernels + 38-theorem zero-choice axiom audit + 3 live tamper gates
python scripts/verify_lean_six_kernels.py

# 2. Differential Oracles: all 9 polyglot & quantum stacks (expect unanimous FNV-1a64: 898c7cd80bcb3456)
python scripts/run_polyglot_stack.py

# 3. Figures & Monograph: regenerate 300-DPI PDF/PNG figures, compile monograph, verify clean-room arXiv tarball
uv run --no-project --with matplotlib --with numpy python scripts/generate_figures.py
python scripts/build_paper.py

# 4. Automated Test Suite: falsifiable claims, Hypothesis property tests, git apply --check patch tests, fixture SHA-256, schema
uv run --no-project --with pytest --with hypothesis --with jsonschema --with pyyaml pytest -v

# 5. Build Standard v1.2.0 Compliance & Checksum Verification
pwsh -NoProfile -File scripts/Audit-Repo.ps1
python scripts/check_readme_axioms.py
python scripts/verify_all.py
```

## Expected Deterministic Invariants
- `data/verification/six_kernel_report.json`: `"all_six_kernels_passed": true`, `"classical_choice_count": 0`, `"sorry_ax_count": 0`, `"all_rejected": true`
- `results/polyglot_stack_report.json`: `"all_engines_passed": true`, `"shared_fnv1a64_digest": "898c7cd80bcb3456"`, `"bit_exact_moonlab_match": true`
- `results/paper_build_report.json`: `"ok": true`, `"overfull_hbox_count": 0`, `"undefined_refs_or_citations": []`, `"arxiv_clean_room_compile_ok": true`

## Replication Log

| Date (UTC) | Replicator & Role | Platform / Toolchain | Scope Verified | Outcome & Notes |
|---|---|---|---|---|
| 2026-12-07 | Alexander Stephen Donahue (author — internal clean-room baseline; **not** independent third-party peer review) | Windows 11 x86-64 · Lean 4.35.0 (6 kernels) · Rust 2021 · Zig 0.15 · Node.js · Python 3.13 · Tectonic | 6 Lean kernels (`38` theorems, `0` `Classical.choice`), 9 polyglot/quantum stacks (`FNV-1a64: 898c7cd80bcb3456`), 300-DPI figures, monograph PDF (`0.00 pt` hboxes), clean-room arXiv tarball, 3 `git apply --check` patches, `pytest` + Hypothesis | **PASS** (author baseline; independent third-party replications are invited via `.github/ISSUE_TEMPLATE/erratum_finding.yml`) |
