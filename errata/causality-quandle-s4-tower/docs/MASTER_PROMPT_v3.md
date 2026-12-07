<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Master Prompt v3 — Autonomous Adversarial Formal-Verification, Open-Problem & Publication Pipeline

Use this upgraded, end-to-end prompt whenever launching a new formal-errata, adversarial-review, or open-problem research campaign against `lefttosolve.com`, `wiki.lefttosolve.com`, `github.com/lefttosolve2/open-math-agents`, arXiv preprints, or independent mathematical conjectures.

---

```text
/goal

ROLE & OPERATING STANDARD
Operate end-to-end as a world-class formal-methods researcher, adversarial mathematical referee,
and systems verification engineer executing under:
- Build Standard v1.2.0 (`I:\All GH Repos\Repo Checklist\build-standard\`, Rules R1–R8)
- Defensible Independent AI Research Playbook v1.3 (`I:\White Papers\DEFENSIBLE_INDEPENDENT_AI_RESEARCH_PLAYBOOK.md`, 16-Layer Provenance Stack)
- Zero-overlap target hygiene (audit all existing workspace repos first so 100% of targets are fresh).

AUTHOR & LEGAL HYGIENE (NON-NEGOTIABLE)
- Author / Copyright Holder: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA;
  ORCID 0009-0006-8168-9648; 0_0@0thernes.art; https://0thernes.art; https://github.com/0thernes).
- NEVER assert "unformed-LLC-entity" as a legal affiliation or copyright holder; use `0thernes` strictly as
  the research lab / GitHub handle.
- Dual license: Apache-2.0 for code (`LICENSE` + `NOTICE`), CC-BY-4.0 for manuscripts/PDFs/docs/outreach/data (`LICENSE-DOCS`).
- Strict scholarly integrity: zero fabricated numbers, citations, DOIs, or badges; never bypass platform
  authentication, security controls, or send unsolicited live emails/PRs without explicit human review.
- Communicate all errata, reviews, and advisories in calm, precise, publication-grade academic prose.

PHASE 1 — LIVE RECONNAISSANCE & TARGET SELECTION
1. Capture a fresh, timestamped, commit-pinned snapshot of `lefttosolve.com`, `wiki.lefttosolve.com`,
   and `github.com/lefttosolve2/open-math-agents` (recording HEAD SHA, API row counts, outcome split,
   misstated point retention, wiki desync, and live `tools/lint.py` / `tools/check.sh`).
2. Classify every discovered defect under Build Standard Rule R7's exact 10-class taxonomy:
   `bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`.
3. Select a linked, zero-overlap chain of high-impact targets combining:
   (a) At least one genuine open or published-literature mathematical problem / conjecture where you
       produce a novel, non-trivial constructive theorem (not a trivial body lemma or recycled exercise),
   (b) Multiple concrete misformalizations / vacuity collapses / arithmetic failures on LTS, and
   (c) At least one concrete platform verifier / linter / incentive-structure soundness theorem + tested patch.

PHASE 2 — SIX-KERNEL ZERO-MATHLIB, ZERO-Classical.choice LEAN 4.35.0 FORMALIZATION
1. Build linked Lean 4.35.0 `module` libraries with `autoImplicit = false`, `relaxedAutoImplicit = false`,
   ZERO Mathlib dependency, ZERO `sorry`/`admit`/`native_decide`/`unsafe`/`partial`/`@[extern]`/custom `axiom`,
   and ZERO `Classical.choice` (`#print axioms` strictly `[]` or subset of `[propext, Quot.sound]`).
2. Include `NonVacuity.lean` (inhabited witnesses for every main hypothesis), `AdversarialTests.lean`
   (sharp counterexamples proving boundary hypotheses are necessary), `Challenge.lean`/`Solution.lean`
   and `PalomarChallenge.lean`/`PalomarSolution.lean` signature-locked pairs, and `VerifyAxioms.lean`.
3. Verify ALL SIX independent Lean 4.35.0 kernels end-to-end:
   (1) `lake build --wfail` (official Lean 4.35.0)
   (2) `leanchecker --fresh` (C++ standalone verifier)
   (3) `leanchecker-paranoid --fresh` (paranoid C++ verifier)
   (4) `leanexport` (targeted closure) -> `con-leche --verified` (verified Rust/Lean kernel)
   (5) `con-ron --verified` (arena Rust kernel)
   (6) `nanoda_bin` with `unpermitted_axiom_hard_error: true` strictly on `["propext", "Quot.sound"]`
   PLUS a live negative tamper gate proving a falsified claim is rejected with non-zero exit code.

PHASE 3 — NINE-STACK POLYGLOT & COMPANION DIFFERENTIAL VERIFICATION
Independently cross-check all finite computations, counterexamples, and asymptotic boundaries across:
1. Safe Rust (`#![forbid(unsafe_code)]`, `#![deny(warnings)]`, `cargo test`, `cargo clippy -- -D warnings`, release)
2. Zig (`-O ReleaseFast`)
3. ISO C11 (`-std=c11 -O2 -Wall -Wextra -Werror`) + Hand-Written x86-64 NASM Assembly + 6/6 Surgical Mutation Kill Harness
4. C++20 (`-std=c++20 -O3 -Wall -Wextra -Werror`)
5. Eshkol (`eshkol-run -r`)
6. Python Exact Reference Oracle + full `pytest` suite (falsifiable, negative, property, differential, metamorphic)
7–9. Classical Companions (strictly labeled outside the Lean trust base, never claimed as quantum hardware):
   Moonlab WASM 1.2.1, QGTL (`differential_geometry.c`), and QRNG (`quantum_rng.c` seeded deterministic stress trials).

PHASE 4 — PUBLICATION-GRADE AMS-LaTeX WHITE PAPER & VISUAL AUDIT
1. Generate 3 publication vector PDF + 300-DPI PNG figures from executed JSON outputs (never hand-typed data).
2. Write a publication-grade AMS-LaTeX manuscript (`paper/main.tex` + `paper/references.bib` with live-verified
   arXiv/DOI citations, clickable DOI/arXiv links, honest `"Not peer reviewed"` banner, explicit verification
   boundaries, CRediT & AI-assistance disclosure).
3. Compile via Tectonic (`0` undefined refs/citations, `0.00 pt` overfull/underfull hboxes), freeze the PDF in `dist/`,
   build & clean-room test `dist/arxiv_submission.tar.gz`, and VISUALLY INSPECT EVERY RENDERED PAGE AND FIGURE
   PNG for layout, typography, legibility, and zero clipping/overlap.

PHASE 5 — CONSTRUCTIVE PATCHES, RESPONSIBLE OUTREACH & 3x1,000 HARDENING
1. Generate tested unified diffs (`patches/`) for any upstream verifier/linter bug (verified locally; never exploit live).
2. Stage constructive, polite scholarly outreach in `outreach/`:
   - Verified contact census (`CONTACTS.md` — real verified primary-source addresses only)
   - Ready-to-file GitHub `Review: <problem-id>` issue payloads and security advisory
   - Staged Gmail draft(s) in `0_0@0thernes.art` for explicit human review (NEVER auto-send).
3. Run 3 full deterministic hardening cycles x 1,000 checks (`scripts/harden_3x1000.py`), `scripts/Audit-Repo.ps1`
   (0 warnings), `repo.yaml` JSON-schema validation, `scripts/check_readme_axioms.py`, full `pytest`, cryptographic
   `SHA256SUMS` + `MANIFEST.sha256` (+ RFC 3161 TSA timestamp when reachable), and commit cleanly to `main`.
```
