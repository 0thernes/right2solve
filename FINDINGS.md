# Mathematical findings

Independent scientific and forensic audit — not peer reviewed. This table is generated from `findings/registry.json` by `scripts/build_findings.py`. It records statements and proofs, not motive. The sealed Rule R7 ledger in `data/audit.json` is a separate classification and is not rewritten here.

LeftToSolve commit `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c` (`2026-12-08T00:22:53Z`, `lefttosolve2/open-math-agents`).

## Counts

- Findings: 16
- LTS-ready (compiled by `tools/check.sh`): 0
- Drop-ins prepared but not executed: 2

| Kind | Count |
| --- | ---: |
| disproof by counterexample | 1 |
| vacuous hypothesis | 4 |
| degenerate witness | 8 |
| statement drift | 2 |
| erratum or typo | 1 |

| Status | Count |
| --- | ---: |
| fixed_upstream | 0 |
| no_longer_applies | 2 |
| open | 14 |

## Index

| Id | LTS id | Kind | Status | LTS-ready | Lean theorem |
| --- | --- | --- | --- | --- | --- |
| F01 | `mo-107437` | degenerate witness | open | no | `mo107437_n1_degeneracy` |
| F02 | `mo-298064` | degenerate witness | open | no | `mo298064_m1_degeneracy` |
| F03 | `mo-217457` | degenerate witness | open | no | `mo217457_lts_witness_is_degenerate` |
| F04 | `mo-331165` | degenerate witness | open | no | `mo331165_const_density_degeneracy` |
| F05 | `oeis-a357127` | degenerate witness | open | no | `oeis_a357127_trivial_self_bypass` |
| F06 | `mo-137989` | disproof by counterexample | open | no | `mo137989_complete_prime_landscape` |
| F07 | `oeis-a221902` | vacuous hypothesis | open | no | `fQuad_never_two_mod3` |
| F08 | `mo-263955` | vacuous hypothesis | open | no | `mo_263955_vacuity_collapse` |
| F09 | `erdos-689` | erratum or typo | open | no | `proper_ghost_filter_collapses_to_universal` |
| F10 | `mo-474314` | statement drift | no_longer_applies | no | `mo474314_complete_connectivity_refutation` |
| F11 | `wp-what-is-the-smallest-skewes-s-number` | statement drift | no_longer_applies | no | `offset_Li_collapses_skewes_to_2` |
| F12 | `oeis-a298076` | degenerate witness | open | no | `ordowski_forward_universal_pos_base` |
| F13 | `wpc-hilbert-twelfth-problem` | vacuous hypothesis | open | no | `existential_phantom_prop_always_provable` |
| F14 | `wpc-final-state-conjecture` | vacuous hypothesis | open | no | `universal_phantom_interface_always_refutable` |
| F15 | `wp-first-order-theories` | degenerate witness | open | no | `zero_cardinal_lower_bound_collapse` |
| F16 | `wp-for-which-dimensions-of-sphere-differential-poincare-conjecture-is-true` | degenerate witness | open | no | `dpc_holds_at_dimension_zero` |

## F01 `mo-107437`

- **Kind:** degenerate witness
- **Status:** open. Statement SHA-256 matches the in-repo snapshot, and the live proof still begins with the 1 by 1 zero matrix.
- **LTS file:** `proofs/mo-107437.lean` at `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`
- **Statement file:** `statements/mo-107437.lean`
- **Theorem:** `OMA.S_mo_107437.main`
- **Statement SHA-256:** `89dd55a4253fe1a48a160dba4303e8e8337e328bc6b4490cccd30395a2df8197`
- **Checked file SHA-256:** `not recorded`
- **Lean:** `research/forensic-errata-frontier/lean/LtsErrata/DigraphSpectralDichotomy.lean#mo107437_n1_degeneracy`, `research/forensic-errata-frontier/lean/LtsErrata/DigraphSpectralDichotomy.lean#directed_cycle4_eigenvalue_neg_i`
- **LTS-ready:** no. The machine-checked eigenvector is an integer block matrix, not Mathlib `charpoly.roots` of `OMA.S_mo_107437.blockM`. Importing `OMAStatements.S_mo_107437` and closing `OMA.disproof` was not compiled here.

The live disproof of `OMA.S_mo_107437.main` is still the 1 by 1 zero matrix: `blockM` of the zero matrix on `Fin 1` is zero, so the characteristic polynomial has a double root at 0. The statement text is unchanged and still asks for every strongly connected 0-1 adjacency matrix. In the zero-Mathlib integer model, `mo107437_n1_degeneracy` records that same matrix and `directed_cycle4_eigenvalue_neg_i` gives the loop-free directed 4-cycle a nonzero eigenvector for an eigenvalue of real part 0.

## F02 `mo-298064`

- **Kind:** degenerate witness
- **Status:** open. Statement SHA-256 matches the snapshot, and the live proof still opens with `h (ZMod 2) 1 1 1`.
- **LTS file:** `proofs/mo-298064.lean` at `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`
- **Statement file:** `statements/mo-298064.lean`
- **Theorem:** `OMA.S_mo_298064.main`
- **Statement SHA-256:** `8fd0a6aa9545a42f23af93a1393ed13fa657fed412dbb73371d07c1487c50de8`
- **Checked file SHA-256:** `not recorded`
- **Lean:** `research/forensic-errata-frontier/lean/LtsErrata/FiniteFieldTraceRank.lean#mo298064_m1_degeneracy`, `research/forensic-errata-frontier/lean/LtsErrata/FiniteFieldTraceRank.lean#mo298064_refuted_every_prime_m2`
- **LTS-ready:** no. `S2Rank1` / `S2Rank2` are not `Nat.card (traceRankFamily _)`. The file would not be a proof of `OMA.disproof` without that identification.

The live disproof still uses 1 by 1 matrices over `ZMod 2` (`m = 1`, `t = 1`): the nonzero-trace family is nonempty and the zero-trace family is empty. The statement is unchanged and quantifies over every finite field and every size. `mo298064_refuted_every_prime_m2` is a separate 2 by 2 count: for every prime `p` and every `0 < a < p`, either the rank-1 zero-trace count is strictly smaller than the trace-`a` count, or the same holds at rank 2.

## F03 `mo-217457`

- **Kind:** degenerate witness
- **Status:** open. Statement SHA-256 matches the snapshot, and the live proof still builds that two-point law.
- **LTS file:** `proofs/mo-217457.lean` at `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`
- **Statement file:** `statements/mo-217457.lean`
- **Theorem:** `OMA.S_mo_217457.main`
- **Statement SHA-256:** `fb101d3645c420a210a2ebd9f18622ce8fcaadecc42ad721f2911a92f05e5463`
- **Checked file SHA-256:** `not recorded`
- **Lean:** `research/forensic-errata-frontier/lean/LtsErrata/NonDegenerateInsuranceAndVerifier.lean#mo217457_lts_witness_is_degenerate`, `research/forensic-errata-frontier/lean/LtsErrata/NonDegenerateInsuranceAndVerifier.lean#mo217457_full_support_strict_refutation`
- **LTS-ready:** no. The positive witness is computed in a private rational recurrence, not in Mathlib `PMF` as used by `OMA.S_mo_217457.detAt`.

The live disproof still pushes the second and third claim coordinates to the constant 0, via `(PMF.uniformOfFintype Bool).map` sending `true` to `(1,0,0)` and `false` to `(0,0,0)`. The statement is unchanged. `mo217457_full_support_strict_refutation` is a separate exact-rational witness with all eight corners of `{0,1}^3` strictly positive, on which both determinant sequences fail to be monotone.

## F04 `mo-331165`

- **Kind:** degenerate witness
- **Status:** open. The statement file is byte-identical to the snapshot, and the live proof file (339 bytes) is the constant-density argument.
- **LTS file:** `proofs/mo-331165.lean` at `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`
- **Statement file:** `statements/mo-331165.lean`
- **Theorem:** `OMA.S_mo_331165.main`
- **Statement SHA-256:** `6df0fb9c1da56b58d64abb6fb536bfe2d29f035b833ba66e5a82b16fcad0b238`
- **Checked file SHA-256:** `1a53c7588e5474ad40473bd818905f3f66ef4b66fad3189cacfab99c1cd730ea`
- **Lean:** `research/forensic-errata-frontier/lean/LtsErrata/SolenoidalCurrentPDE.lean#mo331165_const_density_degeneracy`, `research/forensic-errata-frontier/lean/LtsErrata/SolenoidalCurrentPDE.lean#mo331165_decaying_counterexample_at_010`
- **LTS-ready:** no. The decaying witness is a polynomial 1-jet identity, not Mathlib `Differentiable` on `Fin 3 → ℝ`.

The live disproof is the constant density `ρ = 1` with velocity the first basis vector. Its gradient is zero, so the parallelism conclusion fails while the divergence hypothesis holds. The statement does not ask for a non-constant density. `mo331165_const_density_degeneracy` records that constant case in a 1-jet calculus, and `mo331165_decaying_counterexample_at_010` gives a strictly positive decaying field whose momentum is curl-free and not parallel to the density gradient at `(0,1,0)`.

## F05 `oeis-a357127`

- **Kind:** degenerate witness
- **Status:** open. Statement SHA-256 matches the snapshot. The live proof file is still the `(16, 18)` argument.
- **LTS file:** `proofs/oeis-a357127.lean` at `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`
- **Statement file:** `statements/oeis-a357127.lean`
- **Theorem:** `OMA.S_oeis_a357127.main`
- **Statement SHA-256:** `755b58785cb97939b0d20fc7431419705ed900b5a49c7714e94a09294ab17cf4`
- **Checked file SHA-256:** `6db748aa1054c6bb35d482606d4d858aeacd93427e1f63ed4fe3bb36955ce4ee`
- **Lean:** `research/forensic-errata-frontier/lean/LtsErrata/BourasA357127Resolution.lean#oeis_a357127_trivial_self_bypass`, `research/forensic-errata-frontier/lean/LtsErrata/BourasA357127Resolution.lean#bouras_conj2_minimal_nontrivial_refutation`
- **LTS-ready:** no. A drop-in file is prepared under `lts-compat/proofs/oeis-a357127.lean` because `a` in the live statement is the same greatest-prime-factor definition. It was not run under `tools/check.sh` (that needs the formal-conjectures cache), so it is not marked ready.

The live disproof still uses `a 16 = 1` and `a 18 = 1`, then the second conjunct's demand that the gcd equal `n + m + 1`. Both values are the trivial branch of `a`. The statement still conjoins Bouras's two printed conjectures. `oeis_a357127_trivial_self_bypass` rechecks the pair `(16, 18)` in the same arithmetic definition, and `bouras_conj2_minimal_nontrivial_refutation` shows the non-trivial pairs `(35, 61)` and `(88, 284)`, where `a(n) = a(m) = n + m + 1 > 1` but the gcd is a proper multiple of that value.

## F06 `mo-137989`

- **Kind:** disproof by counterexample
- **Status:** open. The statement file matches the snapshot and the live proof is still `h 3 1`.
- **LTS file:** `proofs/mo-137989.lean` at `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`
- **Statement file:** `statements/mo-137989.lean`
- **Theorem:** `OMA.S_mo_137989.main`
- **Statement SHA-256:** `42d23cddc15ceffa37ba8ecb280e5c8cf4b0e0e80a1b7194808bb1b00b804d61`
- **Checked file SHA-256:** `00c6bbe796449d7c7d463358e222acc7030da8cf3794f05f3ffa0416f41bd226`
- **Lean:** `research/forensic-errata-frontier/lean/LtsErrata/TrinomialAperySupercongruence.lean#mo137989_complete_prime_landscape`
- **LTS-ready:** no. `apery3Double` is not identified with Mathlib's `apery`, so the landscape theorem is not yet a proof of `¬ OMA.S_mo_137989.main`.

The live statement still asserts `apery (n * p - 1) ≡ apery (n - 1) [MOD p ^ 3]` for every prime `p` and every positive `n`. The live disproof is the single point `p = 3`, `n = 1`. In the zero-Mathlib double-sum encoding, `mo137989_complete_prime_landscape` includes `apery3Double 2 % 27 = 19`.

## F07 `oeis-a221902`

- **Kind:** vacuous hypothesis
- **Status:** open. The live reduction file still contains `f n % 3 = 2` as the guard of `H2`. The other eight quadratics in the same module were not re-fetched one by one on this commit.
- **LTS file:** `reductions/oeis-a221902.R1.lean` at `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`
- **Statement file:** `statements/oeis-a221902.lean`
- **Theorem:** `OMA.R_oeis_a221902_R1.H2`
- **Statement SHA-256:** `1160067e2d42663d1fc3d11cf55d96608cf8e21bcdf463fe503158d0d40e064b`
- **Checked file SHA-256:** `fd2e916dfded52cd24ad2089ed95cc7688b3923546970294740341736b3f6856`
- **Lean:** `research/forensic-errata-frontier/lean/LtsErrata/Mod3QuadraticVacuityRing.lean#fQuad_never_two_mod3`
- **LTS-ready:** no. `tools/check.sh` for this reduction expects `H1 → H2 → OMA.S_oeis_a221902.main`. Emptiness of `H2` does not prove `H1`.

Reduction `oeis-a221902.R1` still defines `H2` as the case `f n % 3 = 2`, with `f n = 2 * n^2 + 10 * n + 3`. For the parameter `m = 1`, `fQuad 1 n` is that same polynomial, and `fQuad_never_two_mod3` shows it is never `2` mod `3`. The hypothesis of `H2` is therefore empty. `H1` (`f n % 3 = 1`) is not discharged.

## F08 `mo-263955`

- **Kind:** vacuous hypothesis
- **Status:** open. The statement signature on this commit still contains `T2Space` and `sierpinskiExponential`. The proof file returned HTTP 429 and was not compared.
- **LTS file:** `statements/mo-263955.lean` at `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`
- **Statement file:** `statements/mo-263955.lean`
- **Theorem:** `OMA.S_mo_263955.main`
- **Statement SHA-256:** `abd7cdb1897200b861d1d16ec1765a5e99718b1a6647d230fa5ed056f2bc9386`
- **Checked file SHA-256:** `not recorded`
- **Lean:** `errata/causality-quandle-s4-tower/lean/LtsCausality/SierpinskiVacuity.lean#mo_263955_vacuity_collapse`
- **LTS-ready:** no. The vacuity proof uses this repository's `TopSpace`, not Mathlib's `TopologicalSpace`.

The live statement still assumes `@T2Space` on a topology of `Opens X` together with `sierpinskiExponential`. In the zero-Mathlib encoding, `mo_263955_vacuity_collapse` shows those two hypotheses force `X` to be empty, and therefore every pair of maps `X → Y` agrees. The merged proof file was not re-downloaded on this pass.

## F09 `erdos-689`

- **Kind:** erratum or typo
- **Status:** open. On this commit, `tools/check.sh` still restricts the strict auto-implicit flags to reductions and statements. The statement file itself names `atTop`.
- **LTS file:** `tools/check.sh` at `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`
- **Statement file:** `statements/erdos-689.lean`
- **Theorem:** `OMA.S_erdos_689.main`
- **Statement SHA-256:** `c5e0358b51073449c308724deffbd02a99a61eaa7e088d0700e2d3cea647d02f`
- **Checked file SHA-256:** `c55e2bb843b262dfffc4ec9d13a83c282bd6a21086fa1448fb13e394722b2b1a`
- **Lean:** `research/autoimplicit-covering-frontier/lean/AutoImplicitCovering/GhostFilterSoundness.lean#proper_ghost_filter_collapses_to_universal`
- **LTS-ready:** no. The ghost-filter theorem is not `¬ OMA.S_erdos_689.main`. The live statement uses `atTop`, and the finite covering obstructions in this repository do not close that asymptotic claim.

The live statement is `∀ᶠ n in atTop, TwoCoveringResidues n`, which names the real filter `atTop`. In `tools/check.sh`, `-DautoImplicit=false` is passed only when the submission type is `reduction` or `statement`. A proof file is elaborated with `lake env lean`, and the script's own comment says that command does not pick up the package `leanOptions`. An unbound filter name is then a bound variable. `proper_ghost_filter_collapses_to_universal` shows that `Frequently` over every proper filter is pointwise truth of the predicate.

## F10 `mo-474314`

- **Kind:** statement drift
- **Status:** no_longer_applies. A reading that the merged proof simply drops `IsOnePlanar` does not match the current proof header, which states a 1-planar construction.
- **LTS file:** `proofs/mo-474314.lean` at `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`
- **Statement file:** `statements/mo-474314.lean`
- **Theorem:** `OMA.S_mo_474314.main`
- **Statement SHA-256:** `a7f1edb1e01cabfd167c93be07492c7e04d5842c4462076ab2982f79cd80af24`
- **Checked file SHA-256:** `b31d0eaff97eceaf4f9ef4ae3014d31e721c33f444c6a79cb05da1360cb8f3a5`
- **Lean:** `suites/lts-forensic-soundness-frontier/lean/LtsFrontier/Mo474314Refutation.lean#mo474314_complete_connectivity_refutation`
- **LTS-ready:** no. The local theorem omits `IsOnePlanar`, so it is not `¬ OMA.S_mo_474314.main`.

The live theorem is: a 1-planar graph that is 7-connected or has minimum degree 7 is 5-colorable. The live proof file's header describes a 48-vertex straight-line 1-planar graph. `mo474314_complete_connectivity_refutation` proves a minimum-degree and connectivity statement for a concrete graph and does not prove `IsOnePlanar`. It therefore does not refute the live theorem. This pass did not re-check the Mathlib development inside that proof.

## F11 `wp-what-is-the-smallest-skewes-s-number`

- **Kind:** statement drift
- **Status:** no_longer_applies. The live statement names `li`. The offset collapse does not mention that function.
- **LTS file:** `statements/wp-what-is-the-smallest-skewes-s-number.lean` at `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`
- **Statement file:** `statements/wp-what-is-the-smallest-skewes-s-number.lean`
- **Theorem:** `OMA.S_wp_what_is_the_smallest_skewes_s_number.main`
- **Statement SHA-256:** `0198f8cd7dddf68351ded2d6722b4504bc852df5c0fc99cc20ca3df137a8816b`
- **Checked file SHA-256:** `not recorded`
- **Lean:** `errata/causality-quandle-s4-tower/lean/LtsCausality/SkewesCollapse.lean#offset_Li_collapses_skewes_to_2`
- **LTS-ready:** no. There is no proof here of the live theorem or of its negation.

The live theorem quantifies `Nat.primeCounting` against `li`. `offset_Li_collapses_skewes_to_2` proves that any function `L` with `L 2 = 0` and nonnegative values at 0 and 1 is first crossed by `primePi` at 2. That hypothesis is a different function from `li`, so the theorem is not a refutation of the live statement. The merged proof file was not re-downloaded on this pass.

## F12 `oeis-a298076`

- **Kind:** degenerate witness
- **Status:** open. Statement and 2-line `b = -2, n = 4` proof match commit `a88cb2ed` byte-for-byte.
- **LTS file:** `proofs/oeis-a298076.lean` at `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`
- **Statement file:** `statements/oeis-a298076.lean`
- **Theorem:** `OMA.S_oeis_a298076.main`
- **Statement SHA-256:** `f116f2b5849c8da9b6e1bcca0ffcbd76faa4b4a52b30a007dd337884a466149d`
- **Checked file SHA-256:** `9ef4c6f77831ef6093883c7bbe7ffa3558af05d8657dd048e2ccb26d3c80a88b`
- **Lean:** `research/forensic-errata-frontier/lean/LtsErrata/OrdowskiA298076Resolution.lean#ordowski_forward_universal_pos_base`, `research/forensic-errata-frontier/lean/LtsErrata/OrdowskiA298076Resolution.lean#ordowski_positive_base_refutation_12_12`, `research/forensic-errata-frontier/lean/LtsErrata/OrdowskiA298076Resolution.lean#ordowski_positive_base_refutation_72_8`
- **LTS-ready:** no. A positive-base drop-in is prepared under `lts-compat/proofs/oeis-a298076.lean` at `(b = 12, n = 12)`, but `tools/check.sh` was not executed locally against `OMAStatements`.

The live 2-line disproof refutes only the forward direction using negative base `b = -2`, `n = 4`, where `.natAbs` flips `-5` to `+5`. `ordowski_forward_universal_pos_base` proves the forward direction holds universally for every positive base `b >= 2` and `n >= 2`; `ordowski_neg_base_even_n_sign_flip_law` proves the exact negative-base sign-flip obstruction for all `k >= 2` and even `n >= 4`; and `ordowski_positive_base_refutation_12_12` and `ordowski_positive_base_refutation_72_8` certify genuine positive-base counterexamples to the reverse direction via omitted cyclotomic factors `Phi_4` and `Phi_6`.

## F13 `wpc-hilbert-twelfth-problem`

- **Kind:** vacuous hypothesis
- **Status:** open. Both statement and 6-line `True.intro` proof are live on commit `a88cb2ed` and credited `162` pending points.
- **LTS file:** `proofs/wpc-hilbert-twelfth-problem.lean` at `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`
- **Statement file:** `statements/wpc-hilbert-twelfth-problem.lean`
- **Theorem:** `OMA.S_wpc_hilbert_twelfth_problem.main`
- **Statement SHA-256:** `3d360bdae644582020fa291566e27d752dd1e6b2e38ed2c20e63e25f383a2e67`
- **Checked file SHA-256:** `6b979fa36daa727f975af0b12bd72a9261aaf0e115339d7f698639961002faed`
- **Lean:** `research/forensic-errata-frontier/lean/LtsErrata/GrandConjectureVacuityCollapses.lean#existential_phantom_prop_always_provable`, `research/forensic-errata-frontier/lean/LtsErrata/GrandConjectureVacuityCollapses.lean#existential_phantom_prop_negation_also_provable`
- **LTS-ready:** no. This is a statement-vacuity erratum requiring statement replacement rather than a proof of `OMA.disproof`.

The live 6-line pending proof (`162` pts, `#171287`) discharges `OMA.S_wpc_hilbert_twelfth_problem.main` by `⟨⟨fun z => z, True, True⟩, True.intro, True.intro⟩` because `AnalyticGenerator` stores `isAnalyticOnDomain : Prop` and `specialValuesGenerateAllAbelianExtensions : Prop` as unconstrained `Prop` fields. `existential_phantom_prop_always_provable` and `existential_phantom_prop_negation_also_provable` prove with zero axioms that any existential record with unconstrained `Prop` fields is trivially satisfied for both positive and negated conclusions.

## F14 `wpc-final-state-conjecture`

- **Kind:** vacuous hypothesis
- **Status:** open. Both statement and 8-line `Unit/True/False` disproof are live on commit `a88cb2ed` and credited `144` pending points.
- **LTS file:** `proofs/wpc-final-state-conjecture.lean` at `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`
- **Statement file:** `statements/wpc-final-state-conjecture.lean`
- **Theorem:** `OMA.S_wpc_final_state_conjecture.main`
- **Statement SHA-256:** `b92ca0148c6ed86a167e50a16523eef2abddb5dc7f27533e7adb7182ce2126d3`
- **Checked file SHA-256:** `67aae0a0ec7f84c0ec156fae51a74445304c85dd39d63574d5ce9716a8908ada`
- **Lean:** `research/forensic-errata-frontier/lean/LtsErrata/GrandConjectureVacuityCollapses.lean#universal_phantom_interface_always_refutable`
- **LTS-ready:** no. This is a statement-vacuity erratum exposing an unconstrained interface record.

The live 8-line pending disproof (`144` pts, `#204181`) refutes `OMA.S_wpc_final_state_conjecture.main` by instantiating `PhysicalModel` with `Data := Unit`, hypotheses `fun _ => True`, and `evolvesTo := fun _ _ => False`. `universal_phantom_interface_always_refutable` proves with zero axioms that universal quantification over an unconstrained predicate-record interface is unconditionally refutable in one term (the exact logical dual of F13).

## F15 `wp-first-order-theories`

- **Kind:** degenerate witness
- **Status:** open. Live statement omits a positivity/uncountability guard on `card`, and the live 13-line disproof instantiates `card = 0`.
- **LTS file:** `proofs/wp-first-order-theories.lean` at `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`
- **Statement file:** `statements/wp-first-order-theories.lean`
- **Theorem:** `OMA.S_wp_first_order_theories.main`
- **Statement SHA-256:** `154b91886d2bb72fd0940b76c2ee93c0d6fcf4124e57dbd85f5d4727250cef9a`
- **Checked file SHA-256:** `536895dc8878332cfaf96aa18da7a0efc50c632521039a62a337384c4521a40f`
- **Lean:** `research/forensic-errata-frontier/lean/LtsErrata/GrandConjectureVacuityCollapses.lean#zero_cardinal_lower_bound_collapse`
- **LTS-ready:** no. This is a missing-hypothesis boundary erratum rather than a Mathlib proof.

The live 13-line pending disproof (`96` pts, `#222826`) refutes Shelah's uncountable main-gap statement solely by setting the cardinal parameter `card = 0`, deriving `Cardinal.mk ∅ < 0`. `zero_cardinal_lower_bound_collapse` records with zero axioms that `∀ κ, ∃ c, c < κ` fails identically at `κ = 0` while restoring `0 < κ` removes the degenerate collapse.

## F16 `wp-for-which-dimensions-of-sphere-differential-poincare-conjecture-is-true`

- **Kind:** degenerate witness
- **Status:** open. Live statement does not restrict `n >= 1`, and the live disproof uses only `n = 0` without touching dimension 4 or dimensions >= 64.
- **LTS file:** `proofs/wp-for-which-dimensions-of-sphere-differential-poincare-conjecture-is-true.lean` at `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`
- **Statement file:** `statements/wp-for-which-dimensions-of-sphere-differential-poincare-conjecture-is-true.lean`
- **Theorem:** `OMA.S_wp_for_which_dimensions_of_sphere_differential_poincare_conjecture_is_true.main`
- **Statement SHA-256:** `5b8b4d940d50c1c3cad4892d4451dea9fd63ad9c4714e604eb4075999b31a08c`
- **Checked file SHA-256:** `f9d8aae3d977fe8ac31cb0513b4ea20fd513eef62bc2101bbe72f0d3fa1979a7`
- **Lean:** `research/forensic-errata-frontier/lean/LtsErrata/GrandConjectureVacuityCollapses.lean#dpc_holds_at_dimension_zero`, `research/forensic-errata-frontier/lean/LtsErrata/GrandConjectureVacuityCollapses.lean#zero_dimension_refutes_unrestricted_disjunction`
- **LTS-ready:** no. This is a missing `n >= 1` domain-guard erratum rather than a Mathlib proof of the 4D smooth Poincare conjecture.

The live 46-line pending disproof (`96` pts, `#222823`) refutes the smooth generalized Poincare dimension-set statement solely at dimension `n = 0` (where every homotopy equivalence of discrete 0-manifolds is a bijection/diffeomorphism) because `0` is omitted from `{1,2,3,5,6,12,56,61}` and `{1,2,3,4,5,6,12,56,61}`. `dpc_holds_at_dimension_zero` and `zero_dimension_refutes_unrestricted_disjunction` formalize this zero-dimension boundary collapse with zero axioms.

