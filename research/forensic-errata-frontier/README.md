# The Right2Solve Forensic Errata & Mathematical Resolution Frontier

Cryptographically pinned forensic audit (**E01**–**E19**) of Left to Solve (`lefttosolve.com`, `wiki.lefttosolve.com`, `lefttosolve2/open-math-agents`) paired with **200 zero-Mathlib Lean 4.35.0 theorems** across **12 Palomar flagship claims**, **six independent polyglot verification oracles**, a tested **66-line static-verifier hardening patch**, **15 `review-report.yml` outreach dossiers**, and a **13-page AMS-LaTeX preprint** integrated into [`0thernes/right2solve`](https://github.com/0thernes/right2solve).

[![Version](https://img.shields.io/badge/version-2.1.0-blue.svg)](../../VERSION)
[![License: Code](https://img.shields.io/badge/License-Apache_2.0-green.svg)](../../LICENSE)
[![License: Docs](https://img.shields.io/badge/Docs-CC_BY_4.0-lightgrey.svg)](../../LICENSE-DOCS)
[![Lean](https://img.shields.io/badge/Lean-v4.35.0_(200_theorems,_zero_Mathlib)-purple.svg)](lean/lean-toolchain)
[![Peer Review](https://img.shields.io/badge/peer_review-not_peer_reviewed-orange.svg)](LIMITATIONS.md)

**Maintenance status:** `status: active` (independent research preprint; not externally peer reviewed; `0 / 2,000` grand open conjectures retired).

![Exact Mod-p^3 Franel-4 Harmonic Obstruction W_4(p) Across All 669 Primes p <= 5000](paper/figures/fig3_apery_w4_distribution.png)

---

## Executive Summary

Auditing `lefttosolve2/open-math-agents` (pinned commit `db57a046e3d54f637d35d9d9bae73afc8a145fe0`), `wiki.lefttosolve.com` (build `bbb6516520f25cab040f7d79443838f3ec29202c`), and the live **2026-12-07T12:29:33Z UTC** 48,938-row `/api/solved` ledger uncovered fourteen concrete mathematical, review-integrity, ledger-conservation, and static-verifier defects (**E01**–**E14**). Rather than stopping at critique, we prove complete, non-degenerate, universal resolutions in pure zero-Mathlib Lean 4.35.0 and deliver a tested upstream security patch:

| Area | Key Result | Primary Artifact |
|---|---|---|
| **E15 (`oeis-a298076`, `#30495`)** | Exposes `@rexmhall09` 2-line negative-base `.natAbs` sign-flip witness (`b = -2, n = 4`); proves **universally for ALL positive $b \ge 2$** that Ordowski's forward direction holds, proves the exact negative-base even-$n$ sign-flip law, and certifies **genuine positive-base refutations** via omitted cyclotomic factors $\Phi_4, \Phi_6$ at **`(12, 12)`** and **`(72, 8)`** (strictly `[propext, Quot.sound]`, zero `Classical.choice`; Rust & Python agree on `0` forward failures and `7` positive-base refutations for $b \le 150, n \le 12$) | `lean/LtsErrata/OrdowskiA298076Resolution.lean`, `../../lts-compat/proofs/oeis-a298076.lean` |
| **E16–E19 (Grand Pending Collapses, `498` pts)** | **Zero-axiom (`[]`)** meta-theorems exposing the #1 (`wpc-hilbert-twelfth-problem`, `162` pts, `#171287`, `@AndrewG179`, existential phantom-`Prop` tautology `⟨⟨fun z => z, True, True⟩, True.intro, True.intro⟩`) and #2 (`wpc-final-state-conjecture`, `144` pts, `#204181`, `@faddat`, dual universal `PhysicalModel` `Unit/True/False` collapse) highest-point pending entries on LTS, plus `wp-first-order-theories` (`96` pts, `card = 0`) and `wp-...-differential-poincare-conjecture` (`96` pts, `n = 0` discrete 0-manifold) | `lean/LtsErrata/GrandConjectureVacuityCollapses.lean`, `outreach/12_*`..`15_*` |
| **E13 (`oeis-a357127`, Bouras)** | Exposes `@agchua` PR `#24312` self-authored bundle bypass at `a(16)=a(18)=1` (4th confirmed `prooflen.py` silent overwrite vs `open_review.json`); proves **Bouras Conjecture 1 universally for all $n \ge 2$**, proves **$a(n)=n+m+1$ universally** for Conjecture 2, proves the **exact GCD obstruction law** $d \mid (p^2+3) \land 3 \nmid d$, and certifies minimal sharp refutations `(35, 61)` ($p=97, 13 \mid 97^2+3$) and `(88, 284)` ($p=373, 7 \mid 373^2+3$); cross-checked over $2 \le n \le 5{,}000$ (`4,046` non-trivial, `419` pairs, `29` GCD refutations, `0` discrepancies) | `lean/LtsErrata/BourasA357127Resolution.lean`, `data/live_census_2026_12_07.json` |
| **E14 (Live 2026-12-07 Census)** | **Zero-axiom (`[]`)** machine-checked conservation & collapse proofs over all **48,938** merged entries (`1,378,986` pts, `1,456` contributors): `89.85%` non-confirmed-open point share (`1,239,020 / 1,378,986`), `+97.69%` 48-hour `pending` surge (`8,258 -> 16,325`), and **7/25 Top-25 leaders** (including `#1 @faddat`, `114,682` pts) with `0` confirmed-open solves (`287,399` pts = `20.84%`) | `lean/LtsErrata/LiveCensus20261207.lean`, `data/live_census_2026_12_07.json` |
| **E09 (`mo-137989`, `#37848`)** | Universal all-prime mod-$p^2$ trinomial Apéry supercongruence $A_{p-1}^{(3)} \equiv 1 \pmod{p^2}$ + exact all-prime mod-$p^3$ Franel-4 harmonic obstruction law $W_4(p)$; 669-prime scan ($p \le 5000$) reveals **solitary odd-prime accidental vanishing at $p = 5$** (`[2, 5]` only!) | `lean/LtsErrata/TrinomialAperySupercongruence.lean`, `data/rust_oracle_w4_5000.json` |
| **E01 (`mo-107437`, `#35021`)** | Exposes `prooflen.py` silent overwrite to degenerate $n=1, A=0$; proves universal $C_n$ three-regime Routh–Hurwitz dichotomy $H(c) = -2c(1-c)(2(c-1)^2+1)$, exact $\mathbb{Z}[i]$ $C_4$ eigenvector ($\lambda = -i$), and exact $\mathbb{Z}[\sqrt{5}]$ $C_5$ strict-LHP instability | `lean/LtsErrata/DigraphSpectralDichotomy.lean` |
| **E02 (`mo-217457`, `#28432`)** | Exposes `prooflen.py` silent overwrite from $\sim 1000$-line review to 13-line degenerate $\mathrm{Bern}(1/2)\times\{0\}\times\{0\}$; certifies BOTH comonotonic $W_1$ and **strict full-support 8-corner positive $W_2$** strictly refuting even weak monotonicity of $D_1$ and $D_2$ | `lean/LtsErrata/NonDegenerateInsuranceAndVerifier.lean` |
| **E03 (`mo-298064`, `#24510`)** | Replaces $1 \times 1$ $\mathbb{F}_2$ degeneracy with universal $m = 2$ prime-field stereographic classification across **every prime $p$** (`p = 2`, `p ≡ 3 mod 4`, `p ≡ 1 mod 4` phase switch to $t=2$) + certified $m = 3, t = 1$ over $\mathbb{F}_3, \mathbb{F}_5$ | `lean/LtsErrata/FiniteFieldTraceRank.lean` |
| **E04 (`mo-331165`, `#24394`)** | Replaces constant $\rho \equiv 1$ with exact $1$-jet curl equivalence $\nabla\cdot(\rho(B\times v)) = -B\cdot(\nabla\times(\rho v))$ + strictly positive rapidly decaying rational counterexample ($v \perp \nabla\rho \neq 0$) | `lean/LtsErrata/SolenoidalCurrentPDE.lean` |
| **E05 & E06 (`wiki`)** | Universal mod-3 vacuity proof across all 9 `euler_mersenne` reductions (`6` awarded `102` total pts by Dec 7, `2` merged at `0` pts, `1` open) + constructive Lean 4.35.0 proof of Euler's 1747 theorem for `oeis-a161323.R1` | `lean/LtsErrata/Mod3QuadraticVacuityRing.lean` |
| **E10 & E11 (`lint.py`)** | Exact fixed-cutoff block-density obstruction (`arxiv-2603.18243`); formal graph soundness separation theorem; offline PoC proving live **V1 helper-indirection bypass** across `226/229` (`98.7%`) placeholders + **V3 `'"'` lexer desync**; tested **66-line unified patch** | `patches/lts_verifier_hardening.patch`, `scripts/reproduce_lts_verifier_bugs.py` |
| **E07, E08, E12** | Live StackExchange API audit (`56/286` MO, `2/18` MSE answered on Dec 6; `59/304` on Dec 7; `mo-266659` & `mo-371684` honestly excluded), third overwrite (`mo-463783` `#33235`), stale `open_review.json` date (`3,396` newer entries) & `130` leaked local paths | `data/forensic_evidence_2026_12_06.json`, `outreach/` |

---

## Quickstart

From inside `research/forensic-errata-frontier/`:

```bash
# 1. Build all 163 zero-Mathlib Lean 4.35.0 theorems & verify axioms
lake --dir lean build
lake --dir lean env lean lean/VerifyAxioms.lean

# 2. Independent kernel replay & 4 live negative tamper gates
(cd lean && lake env leanchecker --fresh LtsErrata && lake env leanchecker --fresh Solution && lake env leanchecker --fresh PalomarSolution)
python scripts/test_lean_tamper.py

# 3. Run all 6 independent polyglot verification oracles (asserts 0 discrepancies)
python scripts/differential_check.py

# 4. Run offline LTS tools/lint.py PoC and verify 66-line hardening patch
python scripts/reproduce_lts_verifier_bugs.py

# 5. Run full pytest suite, axiom-drift guard, and SHA-256 manifest verification
python scripts/check_readme_axioms.py
python scripts/build_manifest.py --verify
pytest -v
```

---

## Usage and Examples

See [REPLICATION.md](REPLICATION.md) and [outreach/README.md](outreach/README.md):
- **Inspect the 13-page frozen AMS-LaTeX monograph:** [dist/Donahue_2026_lts_forensic_errata_frontier.pdf](dist/Donahue_2026_lts_forensic_errata_frontier.pdf) (arXiv bundle: [dist/arxiv_submission.tar.gz](dist/arxiv_submission.tar.gz)).
- **Apply the tested verifier patch locally to a checkout of `open-math-agents`:**
  ```bash
  git apply patches/lts_verifier_hardening.patch
  ```
- **Run the safe Rust oracle standalone up to any prime bound `P`:**
  ```bash
  cargo run --release --manifest-path oracles/rust-auditor/Cargo.toml -- --max-prime 5000
  ```
- **Preview non-PR `review-report.yml` GitHub Issue outreach (safe dry-run default; zero PRs):**
  ```powershell
  pwsh -NoProfile -File outreach/submit_issues.ps1
  ```

---

## Verbatim Lean 4.35.0 Axiom Audit

Synchronized byte-for-byte against `lean/AXIOMS.txt` (enforced by `scripts/check_readme_axioms.py` and `pytest`):

<!-- BEGIN_VERBATIM_AXIOMS -->
```text
'Palomar.main_digraph_spectral_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.main_nondegenerate_insurance_refutation' depends on axioms: [propext, Quot.sound]
'Palomar.main_finite_field_trace_rank_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.main_solenoidal_current_pde' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.main_mod3_vacuity_ring_and_euler1747' depends on axioms: [propext, Quot.sound]
'Palomar.main_trinomial_apery_all_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.main_fixed_cutoff_and_verifier_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.main_nonvacuity_and_adversarial_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.main_bouras_a357127_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.main_live_census_2026_12_07' does not depend on any axioms
'Palomar.main_ordowski_a298076_universal' depends on axioms: [propext, Quot.sound]
'Palomar.main_grand_conjecture_vacuity_collapses' does not depend on any axioms
```
<!-- END_VERBATIM_AXIOMS -->

Zero `sorryAx`, zero `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`), zero custom axioms.

---

## Honest Epistemic Boundaries & Citation

- **Not externally peer reviewed.** See [CLAIMS.md](CLAIMS.md), [LIMITATIONS.md](LIMITATIONS.md), and [lean/STATEMENT_FIDELITY.md](lean/STATEMENT_FIDELITY.md) for explicit verification boundaries and falsification criteria.
- **Grand open conjectures:** `0 / 2,000` retired (Odd Perfect Numbers, Mersenne infinitude, and properly scaled Hyman Conjecture 3.17 remain **OPEN**).
- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648), `0_0@0thernes.art`, GitHub/LTS handle `@0thernes`).
