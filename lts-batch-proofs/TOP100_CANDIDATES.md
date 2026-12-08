# LeftToSolve Top 100 Live-Unsolved Candidate Problems (Ranked by Proofs-per-Hour & Scoring v2 Points)

- **Live Verification Basis:** Filtered against `54,644` solved IDs (`lefttosolve.com/api/solved` live `49,930` union `open-math-agents` HEAD `proofs/` `47,813`) + manual Step-0 exclusion of ZFC-independent (`mse-3040258`), stale main-solved re-deals (`mo-373219`, `mo-374033`, `mo-444956`), and vacuous `rfl` statement bugs (`oeis-a389614`, `oeis-a396354`, `oeis-a327035`).
- **Pinned Toolchain:** `leanprover/lean4:v4.33.1` + `google-deepmind/formal-conjectures@9097e2f90e66` (zero-copy junction to 8,322 prebuilt Mathlib `.olean`s).
- **Total Potential Points (Top 100):** `3,026` Scoring v2 points.
- **Delivery Strategy:** LTS supports `[batch]` PRs up to `BATCH_MAX = 200` files (`tools/batch_pr.sh`); every proof targeting an already-merged `statements/<id>.lean`, `reductions/<X>.R<n>.lean` step, or `catalog.json` theorem earns immediate credit with zero 48-hour hold.

| Rank | Problem ID | Tier | Kind | Pts | Est. Rate | Strategy | Notes |
|---:|---|---|---|---:|---|---|---|
| 1 | `mo-506150` | T1-Immediate | `known` | 31 | 8.0/hr | IsAntichain.sperner on inclusion-maximal proper faces (7 lines) | Upper bound on facets of 0/1 polytope via Sperner theorem (1928) |
| 2 | `mo-265088` | T1-Immediate | `known` | 31 | 6.0/hr | OMA.disproof via Uri Bader S_3 positive operator (1-pi(lam))*(1-pi(lam)) | Non-faithfulness of quasiregular vector state for non-normal subgroup |
| 3 | `mo-435725` | T1-Immediate | `known` | 31 | 6.0/hr | Finset.single_le_sum + Perm bijection (15 lines) | Symmetric TSP dual-potential reduced-cost edge elimination |
| 4 | `mse-3626640` | T1-Immediate | `known` | 29 | 6.0/hr | 5 explicit Fermat-Catalan norm_num + Nat.Coprime checks (25 lines) | Five primitive large Fermat-Catalan solutions (Beukers-Zagier/Poonen) |
| 5 | `mse-2271294` | T1-Immediate | `known` | 28 | 5.0/hr | List.reverse symmetry induction (25 lines) | Symmetric TSP single precedence constraint via tour reversal |
| 6 | `mse-4781908` | T1-Immediate | `known` | 28 | 5.0/hr | Finset.image lift/projection + pigeonhole (40 lines) | Doubled-graph reduction for two dominating sets |
| 7 | `mse-122690` | T1-Immediate | `known` | 28 | 5.0/hr | Case split on answer/L/M + Polynomial.eval_add (35 lines) | NP cap coNP closure under symmetric difference |
| 8 | `mse-4782732` | T1-Immediate | `known` | 27 | 6.0/hr | interval_cases n + 47 explicit prime witnesses (50 lines) | Finite ternary Goldbach for all odd 7 <= n <= 99 (Helfgott 2013 finite range) |
| 9 | `mo-405665` | T2-KnownLit | `known` | 31 | 1.0/hr | Hom-complex cohomology isomorphism over field (Manetti 2022 Thm 5.1.6) | Known MO 405665 internal hom Kunneth |
| 10 | `mo-415812` | T2-KnownLit | `known` | 31 | 1.0/hr | Chabauty/elliptic curve y^3 = x^4 + x + 1 rational points | Known MO 415812 rational solutions |
| 11 | `mo-297505` | T2-KnownLit | `known` | 32 | 1.0/hr | Szemeredi-Trotter incidence theorem via crossing number | Known MO 297505 Szemeredi-Trotter |
| 12 | `oeis-a384149` | T2-KnownLit | `known` | 15 | 1.5/hr | Divisor 2-dense block symmetry + Dyck path area | OEIS A384149 symmetric representation of sigma(n) |
| 13 | `oeis-a366417` | T2-KnownLit | `known` | 19 | 1.0/hr | Ramanujan/Eichler-Shimura modular form level-11 identity | A006571 at squarefree n = A366450 (elliptic curve 11a3) |
| 14 | `oeis-a066919` | T2-KnownLit | `known` | 21 | 1.0/hr | Mixed phi/sigma iteration termination via R1.H1 odd-square escape | Known OEIS A066919 |
| 15 | `oeis-a240568` | T2-KnownLit | `known` | 19 | 1.0/hr | Dusart (1998) explicit prime bounds + finite check for n > 8 | Known OEIS A240568 Mandl inequality |
| 16 | `oeis-a400888` | T2-KnownLit | `known` | 19 | 1.5/hr | Surjectivity / divisibility of OEIS A400888 | Known OEIS A400888 |
| 17 | `oeis-a401365` | T2-KnownLit | `known` | 20 | 1.5/hr | Character sum negativity S_{-4}(n) < 0 | Known OEIS A401365 |
| 18 | `oeis-a215041` | T2-KnownLit | `known` | 19 | 1.0/hr | Liang (1976) real cyclotomic discriminant formula | Known OEIS A215041 minpoly(2cos(pi/n)) |
| 19 | `oeis-a344899` | T2-KnownLit | `known` | 19 | 1.0/hr | Sidorenko (2021) odd regular n-gon line arrangement edges | Known OEIS A344899 |
| 20 | `oeis-a261986` | T2-KnownLit | `known` | 19 | 1.0/hr | OMA.disproof via Clift (2008) addition chain m=30958077 | Known OEIS A261986 addition chains |
| 21 | `oeis-a226135` | T2-KnownLit | `known` | 19 | 1.5/hr | Powertrain termination induction | Known OEIS A226135 |
| 22 | `oeis-a362527` | T2-KnownLit | `known` | 19 | 1.5/hr | Strict monotonicity a(n) < a(n+1) | Known OEIS A362527 |
| 23 | `oeis-a354568` | T2-KnownLit | `known` | 20 | 1.0/hr | Muetze-Nummenpalo-Walczak (2023) Kneser graph Hamiltonicity | Known OEIS A354568 |
| 24 | `oeis-a030063` | T2-KnownLit | `known` | 28 | 0.8/hr | He-Togbe-Ziegler (2019) no Diophantine quintuple | Known OEIS A030063 |
| 25 | `oeis-a245595` | T2-KnownLit | `known` | 19 | 1.0/hr | Touchard Bell-number non-divisibility | Known OEIS A245595 |
| 26 | `oeis-a063535` | T2-KnownLit | `known` | 16 | 1.0/hr | Infinitely many prime log-convexity violations | Known OEIS A063535 |
| 27 | `Erdos23.erdos_23.variants.n5` | T2-KnownLit | `known` | 9 | 1.5/hr | Finite graph bipartite deletion on 25 vertices (triangle-free) | Formal-Conjectures Erdos 23 (n=5) |
| 28 | `Erdos723.erdos_723.variants.leq_11` | T2-KnownLit | `known` | 9 | 1.2/hr | Finite projective planes of order <= 11 (Bruck-Ryser + Lam) | Formal-Conjectures Erdos 723 |
| 29 | `Erdos827.erdos_827.variants.n_five_le` | T2-KnownLit | `known` | 14 | 1.5/hr | General-position 5-point empty convex / circumcircle bound <= 37 | Formal-Conjectures Erdos 827 |
| 30 | `Erdos504.erdos_504.variants.sendov` | T2-KnownLit | `known` | 12 | 1.2/hr | Sendov (1995) exact angle alpha_N = pi(1 - 1/n) | Formal-Conjectures Erdos 504 |
| 31 | `Erdos60.erdos_60.variants.two_copies` | T2-KnownLit | `known` | 14 | 1.2/hr | He-Ma-Yang (2021) two C4 copies in extremal graph | Formal-Conjectures Erdos 60 |
| 32 | `Green65.green_65.variants.prime_minus_one` | T2-KnownLit | `known` | 17 | 1.0/hr | Green Open Problem 65 shifted-prime large difference patterns | Formal-Conjectures Green 65 |
| 33 | `Erdos1107.erdos_1107.variants.two` | T2-KnownLit | `known` | 13 | 1.0/hr | Heath-Brown (1988) sums of three squarefull numbers | Formal-Conjectures Erdos 1107 |
| 34 | `mo-104415.R1.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-104415.R1.lean | Level-1 reduction step of mo-104415 (zero 48h hold, immediate credit) |
| 35 | `mo-104444.R1.H1` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-104444.R1.lean | Level-1 reduction step of mo-104444 (zero 48h hold, immediate credit) |
| 36 | `mo-104444.R1.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-104444.R1.lean | Level-1 reduction step of mo-104444 (zero 48h hold, immediate credit) |
| 37 | `mo-105613.R1.H1` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-105613.R1.lean | Level-1 reduction step of mo-105613 (zero 48h hold, immediate credit) |
| 38 | `mo-105613.R1.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-105613.R1.lean | Level-1 reduction step of mo-105613 (zero 48h hold, immediate credit) |
| 39 | `mo-108404.R1.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-108404.R1.lean | Level-1 reduction step of mo-108404 (zero 48h hold, immediate credit) |
| 40 | `mo-111422.R1.H1` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-111422.R1.lean | Level-1 reduction step of mo-111422 (zero 48h hold, immediate credit) |
| 41 | `mo-111422.R1.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-111422.R1.lean | Level-1 reduction step of mo-111422 (zero 48h hold, immediate credit) |
| 42 | `mo-113959.R1.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-113959.R1.lean | Level-1 reduction step of mo-113959 (zero 48h hold, immediate credit) |
| 43 | `mo-114646.R1.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-114646.R1.lean | Level-1 reduction step of mo-114646 (zero 48h hold, immediate credit) |
| 44 | `mo-114646.R2.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-114646.R2.lean | Level-1 reduction step of mo-114646 (zero 48h hold, immediate credit) |
| 45 | `mo-119134.R1.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-119134.R1.lean | Level-1 reduction step of mo-119134 (zero 48h hold, immediate credit) |
| 46 | `mo-124216.R2.H1` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-124216.R2.lean | Level-1 reduction step of mo-124216 (zero 48h hold, immediate credit) |
| 47 | `mo-124216.R2.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-124216.R2.lean | Level-1 reduction step of mo-124216 (zero 48h hold, immediate credit) |
| 48 | `mo-130089.R1.H1` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-130089.R1.lean | Level-1 reduction step of mo-130089 (zero 48h hold, immediate credit) |
| 49 | `mo-130089.R1.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-130089.R1.lean | Level-1 reduction step of mo-130089 (zero 48h hold, immediate credit) |
| 50 | `mo-13128.R1.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-13128.R1.lean | Level-1 reduction step of mo-13128 (zero 48h hold, immediate credit) |
| 51 | `mo-131973.R1.H1` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-131973.R1.lean | Level-1 reduction step of mo-131973 (zero 48h hold, immediate credit) |
| 52 | `mo-131973.R1.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-131973.R1.lean | Level-1 reduction step of mo-131973 (zero 48h hold, immediate credit) |
| 53 | `mo-131973.R2.H1` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-131973.R2.lean | Level-1 reduction step of mo-131973 (zero 48h hold, immediate credit) |
| 54 | `mo-131973.R2.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-131973.R2.lean | Level-1 reduction step of mo-131973 (zero 48h hold, immediate credit) |
| 55 | `mo-13394.R1.H1` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-13394.R1.lean | Level-1 reduction step of mo-13394 (zero 48h hold, immediate credit) |
| 56 | `mo-134257.R1.H1` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-134257.R1.lean | Level-1 reduction step of mo-134257 (zero 48h hold, immediate credit) |
| 57 | `mo-134257.R1.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-134257.R1.lean | Level-1 reduction step of mo-134257 (zero 48h hold, immediate credit) |
| 58 | `mo-136061.R1.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-136061.R1.lean | Level-1 reduction step of mo-136061 (zero 48h hold, immediate credit) |
| 59 | `mo-138069.R1.H1` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-138069.R1.lean | Level-1 reduction step of mo-138069 (zero 48h hold, immediate credit) |
| 60 | `mo-138069.R1.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-138069.R1.lean | Level-1 reduction step of mo-138069 (zero 48h hold, immediate credit) |
| 61 | `mo-139058.R1.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-139058.R1.lean | Level-1 reduction step of mo-139058 (zero 48h hold, immediate credit) |
| 62 | `mo-139058.R2.H1` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-139058.R2.lean | Level-1 reduction step of mo-139058 (zero 48h hold, immediate credit) |
| 63 | `mo-139058.R2.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-139058.R2.lean | Level-1 reduction step of mo-139058 (zero 48h hold, immediate credit) |
| 64 | `mo-141953.R1.H1` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-141953.R1.lean | Level-1 reduction step of mo-141953 (zero 48h hold, immediate credit) |
| 65 | `mo-141953.R1.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-141953.R1.lean | Level-1 reduction step of mo-141953 (zero 48h hold, immediate credit) |
| 66 | `mo-14303.R1.H1` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-14303.R1.lean | Level-1 reduction step of mo-14303 (zero 48h hold, immediate credit) |
| 67 | `mo-14303.R1.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-14303.R1.lean | Level-1 reduction step of mo-14303 (zero 48h hold, immediate credit) |
| 68 | `mo-143656.R2.H1` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-143656.R2.lean | Level-1 reduction step of mo-143656 (zero 48h hold, immediate credit) |
| 69 | `mo-143656.R2.H2` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-143656.R2.lean | Level-1 reduction step of mo-143656 (zero 48h hold, immediate credit) |
| 70 | `mo-144081.R1.H1` | T3-Level1Step | `open_step` | 25 | 3.0/hr | Direct proof or disproof of merged Level-1 hypothesis in reductions/mo-144081.R1.lean | Level-1 reduction step of mo-144081 (zero 48h hold, immediate credit) |
| 71 | `mo-9731` | T4-HighValOpen | `open` | 94 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=115) | Polynomial representing all nonnegative integers |
| 72 | `mo-3332` | T4-HighValOpen | `open` | 87 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=115) | Two commuting mappings in the disk |
| 73 | `mo-52552` | T4-HighValOpen | `open` | 62 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=115) | Nontrivial finite group with trivial group homologies? |
| 74 | `mo-17313` | T4-HighValOpen | `open` | 50 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=112.5) | Is it possible to dissect a disk into congruent pieces, so that a neighborhood o |
| 75 | `mo-60011` | T4-HighValOpen | `open` | 48 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=112.0) | Trees in groups of exponential growth |
| 76 | `mo-27861` | T4-HighValOpen | `open` | 46 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=111.5) | Periodic Automorphism Towers |
| 77 | `mo-315828` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Can the partition function $p(n)$ take perfect power values? |
| 78 | `mo-207565` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Differences associated with differences of primes: are they all 1,2,3? |
| 79 | `mo-226001` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Some Questions on the Collatz conjecture (reexpressed as "equivalence relation") |
| 80 | `mo-454946` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Can the optimal packing density in $\mathbb{Z}^d$ be irrational? |
| 81 | `mo-138368` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Tarski Monster group with prime 5 |
| 82 | `mo-501564` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Polynomial identification of natural numbers |
| 83 | `mo-18882` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | $f\circ f=g$ revisited |
| 84 | `mo-415442` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Are braid groups known to not be linear over $\mathbb{Z}$? |
| 85 | `mo-74932` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Positive universal sum of fourth powers with coefficients |
| 86 | `mo-297655` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Is a stronger version of the Erdős-Turan conjecture on arithmetic progessions re |
| 87 | `mo-360496` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | A conjecture involving $P_n=\prod_{k=1}^np_k$ |
| 88 | `mo-512119` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Do there exist polynomials of degree and height $M$ taking prime values at $1, 2 |
| 89 | `mo-26799` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Polynomials with roots in convex position |
| 90 | `mo-350448` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Sidon sets in finite groups |
| 91 | `mo-301039` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Does each odd prime $p$ have a primitive root $g < p$ which is the sum of two ce |
| 92 | `mo-464253` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Is the monster group maximal in SO(196883)? |
| 93 | `mo-168426` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Non-linear expanders? |
| 94 | `mo-515645` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Is the poset of ordered partitions (Fubini poset) Sperner? Maximum antichains in |
| 95 | `mo-468145` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Number of $F_p$-matrices ac=ca, bd = db , ad - da = cb - bc is polynomial in p ? |
| 96 | `mo-363834` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | A conjecture on circular permutations of n elements in an abelian group of odd o |
| 97 | `mo-315679` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Chen primes and permutations |
| 98 | `mo-13394` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Finite Rank Commutators |
| 99 | `mo-149560` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Do the coefficients of these irreducible polynomials always become periodic? |
| 100 | `mo-153208` | T4-HighValOpen | `open` | 42 | 1.0/hr | Direct proof/disproof or Level-1 reduction (tractability=110.5) | Is the Poset of Graphs Automorphism-free? |
