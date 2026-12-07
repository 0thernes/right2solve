# Frequently Asked Questions (`docs/faq.md`)

### 1. Does this suite claim to solve any of LTS's 2,000 grand open conjectures?
**No.** As explicitly stated in `README.md`, `LIMITATIONS.md`, `CLAIMS.md`, and `paper/main.tex`, this work retires **`0 / 2,000`** grand open conjectures. Every Lean theorem proves either (a) a formal refutation or erratum of a misformalized LTS statement/tool at pinned commit `703e2bea`, or (b) a constructive resolution of the repaired finite/algebraic/combinatorial obstruction (`Link 1`–`Link 5`).

### 2. Why zero-Mathlib and zero-`Classical.choice`?
Because `open-math-agents` formalizations often pull in massive transitive dependency graphs where proof-irrelevance (`Prop` erasure) or classical axioms silently mask non-constructive shortcuts (`ERR-02`, `mo-172350`). Building exclusively on Lean 4.35.0 Core (`Init`) with **0 `Classical.choice`** across all **38 / 38** audited theorems eliminates dependency bloat and enables fast, standalone verification across **6 independent Lean kernels** (`lake`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`).

### 3. Are the Rust, Zig, C11, C++20, ASM, Moonlab, QGTL, and QRNG engines part of the formal trust base?
**No.** They are strictly **outside** the Lean kernel trust base. They provide independent classical differential, fuzz, mutation, and geometric cross-checks against the exact mathematical models proved in Lean. Moonlab WASM, QGTL C11, and QRNG C11 are 100% deterministic classical simulations — no quantum hardware is claimed.

### 4. Why did `lefttosolve.com/api/solved` return HTTP 503?
During the live reconnaissance window (`2026-12-07T08:38Z`), the public `api/solved` endpoint returned HTTP `503 Service Unavailable`. Rather than fabricating or extrapolating counts, we recorded the exact `503` status in `data/lts_2026_12_07_snapshot/lts_forensic_snapshot.json` and anchored ledger counts strictly to verified static wiki/git snapshots (`5886597c` and the pinned 42,934-row ledger).

### 5. Is this paper peer reviewed?
**No.** `dist/Donahue_2026_lts_epistemic_collapse_frontier.pdf` is a versioned research preprint (`v1.0.0`). External peer review and independent third-party replications are explicitly welcomed.
