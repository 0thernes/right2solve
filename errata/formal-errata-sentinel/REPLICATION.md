# Independent Replication Protocol (`REPLICATION.md`)

Every mathematical theorem, exact computation, figure, and empirical digest in `formal-errata-sentinel` can be reproduced offline from a clean clone.

## Prerequisites
- Lean 4 `v4.35.0` via `elan` (zero Mathlib download needed; builds in `< 15 s`)
- Rust `1.94+` (`cargo`), Zig `0.17.0`, GCC/G++ (`-std=c11`, `-std=c++20`, `as`), Python `3.9+` (`pytest`, `hypothesis`, `matplotlib`, `numpy`, `PyMuPDF`, `jsonschema`, `PyYAML`), Tectonic `0.17.0`

## Step-by-Step Clean-Clone Verification

```bash
# 1. Lean 4.35.0 clean kernel + axiom + leanchecker + negative tamper verification
cd lean && lake clean && lake build --wfail && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh FormalErrataSentinel && lake env leanchecker --fresh Solution && cd ..
python scripts/test_lean_negative_tamper.py
python scripts/check_readme_axioms.py

# 2. Polyglot native build & 6-way bit-exact cross-check (incl. exhaustive 1,048,576 n=5 census)
cd native/rust-sentinel && RUSTFLAGS="-D warnings" cargo build --release && cd ../..
gcc -std=c11 -O3 -Wall -Wextra -Werror -pedantic native/c-oracle/main.c native/asm-kernel/lexer_scan.S -o native/bin/c_oracle
g++ -std=c++20 -O3 -Wall -Wextra -Werror native/cpp-oracle/main.cpp native/asm-kernel/lexer_scan.S -o native/bin/cpp_oracle
cd native/zig-oracle && zig build-exe -O ReleaseSafe -femit-bin=../bin/zig_oracle src/main.zig && cd ../..
./native/rust-sentinel/target/release/formal-errata-sentinel --out data/digraph_n5_census.json
python scripts/verify_oracle.py

# 3. Full pytest verification suite (differential, Hypothesis property, adversarial, mutation, integrity)
python -m pytest -v

# 4. Figures + AMS-LaTeX monograph (`0.00 pt` hboxes) + Build Standard v1.2.0 audit
python scripts/generate_figures.py
cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates --keep-logs && cd ..
pwsh -File scripts/Audit-Repo.ps1 -Path .
```

## Replication Log

| Date | Replicator | Platform & Toolchains | Outcome | Notes |
|---|---|---|---|---|
| 2026-12-06 | Alexander Stephen Donahue (author clean-room verification) | Windows x86-64, Lean 4.35.0, Rust 1.94.1, Zig 0.17.0, GCC 16.1.0, Tectonic 0.17.0, Python 3.9.13 | PASS (6-way BIT_EXACT_PASS, 43/43 Lean zero `Classical.choice`, `0.00 pt` PDF, clean-room arXiv tarball verified) | Initial v1.0.0 baseline; external independent replications welcome via PR/Issue. |
