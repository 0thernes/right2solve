<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Frequently Asked Questions (`docs/faq.md`)

**Q1: Did you find any malicious exploits or `sorry` cheats merged on `lefttosolve2/open-math-agents` `main`?**  
No. Our full-corpus scan of all `71,343` merged proof and reduction files at commit `c9fb3b6d` confirmed **zero** wild forbidden keywords (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern]`, `ofReduceBool`, `trustCompiler`) and **zero** wild lexer exploits. All documented proof issues are mathematical degeneracy (`n=1` graph, `1x1` matrix, constant field, zero random variables), review-to-main proof-golf overwrites, or statement omissions — plus static-gate defects in `tools/`.

**Q2: Why is one finding in `tools/lint.py` withheld from the public repository?**  
To comply strictly with upstream `SECURITY.md` and coordinated responsible disclosure. Only the abstract six-state automaton soundness theory (`Link6_LexerSoundness.lean`) is published; zero concrete exploit strings appear anywhere in this public repo, PDF, or archival mirrors.

**Q3: Why avoid Mathlib and `Classical.choice` in `lean/LtsSpectralAtlas/`?**  
Avoiding Mathlib and `Classical.choice` makes clean builds finish in `< 1s`, keeps the `leanexport` NDJSON export compact (`336.12 MiB`), enables independent verification across all **six Lean kernels** (`lean 4.35.0`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`), and ensures every single theorem is constructive (`[]` or `[propext, Quot.sound]`).

**Q4: Are Moonlab WASM, QGTL C11, or QRNG C11 part of the formal proof?**  
No. They are strictly isolated in Layer 3 (`LIMITATIONS.md`). Moonlab and QGTL perform IEEE-754 `float64` `numerical_approximation` checks, and Tsotchke's QRNG library is compiled purely as a classical deterministic 64-bit integer PRNG mixer for `120,000` randomized tests — never physical quantum randomness.

**Q5: Does this paper claim peer review or retirement of Mega-Atlas grand-challenge problems?**  
No. It is explicitly labeled **Not peer reviewed** and claims **0 / 1,900** Mega-Atlas retirements.
