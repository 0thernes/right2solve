# Left to Solve — Top 100 Live-Unsolved Candidate Problems Ranked by Proofs-Per-Hour

- **Filtered against live `https://lefttosolve.com/api/solved`:** `49,918` solved IDs excluded (`0` overlap verified).
- **Total ranked candidates:** `100` (25 Tier-1 high-PPH `extra3` known theorems, 25 Tier-2 already-merged `formal-conjectures` / `OMAReductions` finite & known targets, 50 Tier-3 already-merged `statements.json` & computational targets).
- **Target toolchain:** Lean `v4.33.1` + Mathlib (prebuilt `8,322` `.olean` cache), zero `sorry`, zero `native_decide`, axioms strictly in `[propext, Classical.choice, Quot.sound]`.

| Rank | Problem ID | Pool | Est. LTS Pts | Est. PPH | Domain | Exact Target / Strategy |
|---:|---|---|---:|---:|---|---|
| 1 | `mo-44918` | `extra3` | 45 | 10.0 | Algebra | Known theorem (Bourbaki Algebra III.9): Transitivity of algebra norms N_{A/C} = N_{B/C} ∘ N_{A/B} and traces for finite free algebras |
| 2 | `mo-143909` | `extra3` | 45 | 8.0 | Group Theory | Known theorem (Fuchs / Robinson): Every pair in a common cyclic subgroup iff every f.g. subgroup is cyclic (locally cyclic => abelian) |
| 3 | `mo-416421` | `extra3` | 45 | 8.0 | Algebra / Symmetric Functions | Known identity (Newton identities / Macdonald I.2): Z[(n-1)! p_n] = Z[n! h_n] in symmetric functions |
| 4 | `mo-361251` | `extra3` | 45 | 6.0 | Algebraic NT / Polynomials | Known theorem (Stickelberger 1897 / Schur 1929): Monic f,g in Z[X] with f ≡ g (mod 2) and odd Δ_f satisfy Δ_f ≡ Δ_g (mod 8) |
| 5 | `mo-121887` | `extra3` | 45 | 5.0 | Commutative Algebra / Topology | Known theorem (Atiyah-MacDonald / Stacks 00PD): Zero-dimensional commutative ring <=> Spec(R) is Hausdorff (plus AC equivalence context) |
| 6 | `mo-471764` | `extra3` | 45 | 5.0 | Noncommutative Ring Theory | Known theorem (Goldie 1960 / Lam §11): Semiprime right nonsingular ring of finite uniform dim has y ∈ I with I ∩ r.ann(y) = 0 |
| 7 | `mo-122345` | `extra3` | 45 | 4.0 | Linear Algebra | Known theorem (Frobenius 1910 / Taussky-Zassenhaus 1959): Every n×n matrix A over a field F is similar to its transpose A^T |
| 8 | `mo-454133` | `extra3` | 45 | 4.0 | Discrete Geometry / Combinatorics | Known theorem (Schläfli 1852 / Zaslavsky 1975): Hyperplane arrangement region bound ∑_{j=0}^k C(n,j) + degree-d surface bound |
| 9 | `mo-499646` | `extra3` | 45 | 4.0 | Probability / Measure Theory | Known counterexample (Bingham / Purves-Sudderth): CLT fails for finitely additive probability measures |
| 10 | `mo-142302` | `extra3` | 45 | 3.0 | Group Theory / Amenability | Known theorem (Tarski 1929 / von Neumann): Extension of non-paradoxical groups is non-paradoxical |
| 11 | `mo-267199` | `extra3` | 45 | 3.0 | Finite Group Representations | Known theorem (Frobenius 1896): Character table formula for commutators (Parts A & B) |
| 12 | `mo-33359` | `extra3` | 45 | 3.0 | Algebraic Combinatorics | Known identity (Eğecioğlu-Remmel 1990): Kostka matrix inverse identity K^{-1} K = I |
| 13 | `mo-341407` | `extra3` | 45 | 3.0 | Commutative Algebra | Known theorem (Auslander-Goldman 1960): Equivalence of Azumaya algebra and central separable algebra over local rings |
| 14 | `mo-446552` | `extra3` | 45 | 3.0 | Real Analysis | Known theorem (Baire 1899): Upper semicontinuous bounded functions on [0,1] are pointwise limits of Lipschitz functions |
| 15 | `mo-456764` | `extra3` | 45 | 3.0 | Number Theory / Bernoulli | Known theorem (Sylvester 1861 / Lipschitz 1884): a^{k+1}(a^{2k}-1) B_{2k}/(2k) ∈ Z for all a ∈ Z, k ≥ 1 |
| 16 | `mo-179168` | `extra3` | 45 | 2.5 | Linear Algebra / Combinatorics | Hyperplane avoiding two linearly independent sets over F_5 (Alon-Jaeger-Tarsi small/general analysis) |
| 17 | `mo-21544` | `extra3` | 45 | 2.5 | Linear Algebra | Known theorem (Gow 1980 / Horn-Merino 1995): Every square matrix over a field is congruent to its transpose |
| 18 | `mo-230767` | `extra3` | 45 | 2.5 | Finite Fields | Splitting subspaces W ⊕ Wθ ⊕ ... ⊕ Wθ^{m-1} = GF(q^{mn}) => W = a·GF(q^n) |
| 19 | `mo-328366` | `extra3` | 45 | 2.5 | Convex Geometry | Known theorem (Cauchy 1841): Cauchy surface area formula (average shadow area = 1/4 surface area in R^3) |
| 20 | `mo-136548` | `extra3` | 45 | 2.0 | Algebra / Witt Vectors | Known theorem: W(k_1) ⊗_{Z_p} W(k) ≅ ⊕ W(l_i) for finite field k_1 / F_p and perfect field k |
| 21 | `mo-364141` | `extra3` | 45 | 2.0 | Real Analysis / Inequalities | Sharp Hardy-type weighted integral inequality on [0,1] |
| 22 | `mo-368964` | `extra3` | 45 | 2.0 | Lie / Geometric Group Theory | Known theorem (Cartan / Mostow): Closed connected semisimple subgroup of E(n) fixes a point, hence conjugate into O(n) |
| 23 | `mo-419631` | `extra3` | 45 | 2.0 | Group Theory | Permuting finite-index subgroups of finitely generated residually finite groups of polynomial growth |
| 24 | `mo-507444` | `extra3` | 45 | 2.0 | Representation Theory | Known theorem (Young / Frobenius-Schur): Every complex irreducible representation of S_n is real (indicator +1) |
| 25 | `mo-97194` | `extra3` | 45 | 2.0 | Graph Theory | Special Hamiltonian 1-factorization of (k+1)-regular bipartite graphs |
| 26 | `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1` | `oma_reduction_step` | 11 | 2.0 | Finite Geometry (SAT) | Unsolved finite reduction step: Triple M 5 7 12 → False on Fin 92 |
| 27 | `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2` | `oma_reduction_step` | 11 | 2.0 | Finite Geometry (SAT) | Unsolved finite reduction step: Triple M 5 7 13 → False on Fin 92 |
| 28 | `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3` | `oma_reduction_step` | 11 | 2.0 | Finite Geometry (SAT) | Unsolved finite reduction step: Triple M 5 7 14 → False on Fin 92 |
| 29 | `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1` | `oma_reduction_step` | 11 | 2.0 | Finite Geometry (SAT) | Unsolved finite reduction step: Triple M 3 8 11 → False on Fin 92 |
| 30 | `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2` | `oma_reduction_step` | 11 | 2.0 | Finite Geometry (SAT) | Unsolved finite reduction step: Triple M 3 8 15 → False on Fin 92 |
| 31 | `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3` | `oma_reduction_step` | 11 | 2.0 | Finite Geometry (SAT) | Unsolved finite reduction step: Triple M 3 8 16 → False on Fin 92 |
| 32 | `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1` | `oma_reduction_step` | 11 | 2.0 | Finite Geometry (SAT) | Unsolved finite reduction step: Triple M 4 6 10 → False on Fin 92 |
| 33 | `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2` | `oma_reduction_step` | 11 | 2.0 | Finite Geometry (SAT) | Unsolved finite reduction step: Triple M 4 6 17 → False on Fin 92 |
| 34 | `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H3` | `oma_reduction_step` | 11 | 2.0 | Finite Geometry (SAT) | Unsolved finite reduction step: Triple M 4 6 18 → False on Fin 92 |
| 35 | `Erdos827.erdos_827.variants.n_five_le` | `formal_conjectures` | 40 | 1.5 | Discrete Geometry | Known theorem (Martínez-Roldán-Pensado 2015, Thm 1.2): n_5 ≤ 37 distinct circumradii |
| 36 | `OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1` | `oma_reduction_step` | 11 | 1.5 | Combinatorial NT | Unsolved modular step: q % 9450 ∈ [952, 2842, 4732] evil binomial coeff |
| 37 | `OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2` | `oma_reduction_step` | 11 | 1.5 | Combinatorial NT | Unsolved modular step: q % 9450 ∈ [3682, 5572, 9352] evil binomial coeff |
| 38 | `Erdos1.erdos_1.variants.least_N_9` | `formal_conjectures` | 40 | 1.2 | Additive Combinatorics | Known finite result (OEIS A276661 / Bohman 1996): Minimal N for 9-element sum-distinct set is 161 |
| 39 | `Firoozbakht.firoozbakht_conjecture_consequence` | `formal_conjectures` | 40 | 1.2 | Analytic NT | Known theorem (Sinha 2010 / Kourbatov 2015): Firoozbakht conjecture => p_{n+1} - p_n < (log p_n)^2 - log p_n for n > 4 |
| 40 | `Erdos1182.erdos_1182.variants.small_values` | `formal_conjectures` | 40 | 1.0 | Graph Theory | Known finite table (BEFRS80 / BBH98): Exact values of F(n), f(n) for n = 2..12 |
| 41 | `Erdos23.erdos_23.variants.n5` | `formal_conjectures` | 40 | 1.0 | Graph Theory | Known finite result (Balogh-Clemen-Lidický / McKay): Every triangle-free 25-vertex graph is 25-edge-close to bipartite |
| 42 | `Erdos60.erdos_60.variants.two_copies` | `formal_conjectures` | 40 | 1.0 | Extremal Graph Theory | Known theorem (He-Ma-Yang 2021): Above ex(n, C_4) guarantees ≥ 2 copies of C_4 |
| 43 | `OeisA247824.conjecture_2` | `formal_conjectures` | 40 | 1.0 | Computational NT | Known disproof (Nguyen-Dang 2026): Counterexample n = 1,322,164 to a(n) < n(n-1) |
| 44 | `SnakeInBox.coil_small_dimensions` | `formal_conjectures` | 40 | 1.0 | Combinatorics | Known finite result: Longest coil-in-the-box for d = 0..8 is [0,0,4,6,8,14,26,48,96] |
| 45 | `SnakeInBox.snake_small_dimensions` | `formal_conjectures` | 40 | 1.0 | Combinatorics | Known finite result: Longest snake-in-the-box for d = 0..8 is [0,1,2,4,7,13,26,50,98] |
| 46 | `Green5.green_5.variants.kedlaya` | `formal_conjectures` | 40 | 0.9 | Group Theory / Comb | Known theorem (Kedlaya 1997 / Babai-Sós 1985): Product-free sets in finite groups lower bound |
| 47 | `erdos-634` | `oma_statements` | 45 | 0.8 | Geometry | Already-merged statement: Beeson-Roşu (2026) prime p ≡ 3 (mod 4), p > 3 cannot cut triangle into p congruent pieces |
| 48 | `mse-3925067` | `oma_statements` | 45 | 0.8 | Group Theory | Already-merged statement: No group G has Aut(G) ≅ (ℝ, +) |
| 49 | `Erdos504.erdos_504.variants.sendov` | `formal_conjectures` | 40 | 0.8 | Discrete Geometry | Known theorem (Sendov 1995): Exact minimax angle α_N for 2^{n-1} < N ≤ 2^n |
| 50 | `Erdos697.erdos_697.parts.i` | `formal_conjectures` | 40 | 0.8 | Number Theory | Known theorem (Hall 1992): δ(m, α) → 0 for α < 1/log 2 |
| 51 | `Erdos697.erdos_697.parts.ii` | `formal_conjectures` | 40 | 0.8 | Number Theory | Known theorem (Hall 1992): δ(m, α) → 1 for α > 1/log 2 |
| 52 | `mo-439892` | `oma_statements` | 45 | 0.7 | Additive NT | Already-merged statement: Goldbach with {1}∪Primes implies standard Goldbach |
| 53 | `Erdos402.erdos_402` | `formal_conjectures` | 40 | 0.7 | Number Theory | Known theorem (Graham conj., Balasubramanian-Soundararajan 1996): ∃ a,b ∈ A, gcd(a,b) ≤ a/|A| |
| 54 | `arxiv-2608.27058` | `oma_statements` | 50 | 0.6 | Combinatorics | Already-merged statement: Euler zigzag preperiod(p^r) ≥ r - 2 for odd prime p |
| 55 | `mo-144208` | `oma_statements` | 45 | 0.6 | Number Theory | Already-merged statement: (∑_{k=1}^n k^a)^b = ∑_{k=1}^n k^c classification |
| 56 | `mo-153208` | `oma_statements` | 45 | 0.6 | Graph Theory / Posets | Already-merged statement: Poset of n-vertex graphs (n ≥ 5) is automorphism-free |
| 57 | `mo-273976` | `extra3` | 45 | 0.6 | Finite Groups | Is every group of order 2^p - 1 (p prime) abelian? |
| 58 | `mo-302095` | `oma_statements` | 45 | 0.6 | Number Theory | Already-merged statement: Nonvanishing of Hankel Möbius determinants det[μ(i+j-1)] and det[μ(i+j)^2] |
| 59 | `mo-315770` | `oma_statements` | 45 | 0.6 | Number Theory | Already-merged statement: ∑_{d|n} 1/(d+1) is never an integer |
| 60 | `mo-405593` | `oma_statements` | 45 | 0.6 | Polynomials | Already-merged statement: Irreducibility of Erdős polynomials ∑_{0≤i,j≤n} x^{ij} over Q |
| 61 | `mo-415812` | `oma_statements` | 45 | 0.6 | Diophantine | Already-merged statement: Rational points on y^3 = x^4 + x + 1 |
| 62 | `mo-476578` | `oma_statements` | 45 | 0.6 | Number Theory | Already-merged statement: {σ(n)/φ(n) : n ≥ 1} = {r ∈ Q : r ≥ 1} |
| 63 | `mo-515472` | `extra3` | 45 | 0.6 | Finite Groups / Linear Algebra | Pascal matrix P_n and P_n^T generate SL_n(F_p) for p > n ≥ 2 |
| 64 | `arxiv-1807.00908` | `oma_statements` | 50 | 0.5 | Dynamical Systems | Already-merged statement: 7x ± 1 map orbit reaches 1 |
| 65 | `arxiv-1809.04421` | `oma_statements` | 50 | 0.5 | Combinatorics | Already-merged statement: Infinitely many infertility numbers |
| 66 | `arxiv-1907.01249` | `oma_statements` | 50 | 0.5 | Graph Theory | Already-merged statement: Elegant odd-prime path labeling for all n ≥ 2 |
| 67 | `arxiv-2506.01830` | `oma_statements` | 50 | 0.5 | Number Theory | Already-merged statement: Divisor-sum Collatz map reaches 1 |
| 68 | `arxiv-2603.17434` | `oma_statements` | 50 | 0.5 | Number Theory | Already-merged statement: |{1 ≤ a < n : n | a^2-1, a | n^2-1}| ≤ 3 |
| 69 | `mo-131973` | `oma_statements` | 45 | 0.5 | Number Theory | Already-merged statement: p | ∑_{k=1}^{p-1} k^k iff p ∈ {17, 19} |
| 70 | `mo-239499` | `oma_statements` | 45 | 0.5 | Number Theory | Already-merged statement: N = n^2 + 4 (odd n) prime iff N | 2^{(N-1)/2} + 1 |
| 71 | `mo-306760` | `extra3` | 45 | 0.5 | Number Theory | Are all nonunitary perfect numbers of the form 4k (k even perfect)? |
| 72 | `mo-324865` | `extra3` | 45 | 0.5 | Polynomials | Irreducibility of q-factorial plus 1 over Q[q] |
| 73 | `mo-331984` | `oma_statements` | 45 | 0.5 | Number Theory | Already-merged statement: ∀ m > 1, ∃ 1 ≤ n ≤ m^2 - m, φ(m+n) | n |
| 74 | `mo-342353` | `oma_statements` | 45 | 0.5 | Number Theory | Already-merged statement: Converse of Morley's congruence mod n^3 |
| 75 | `mo-417511` | `oma_statements` | 45 | 0.5 | Number Theory | Already-merged statement: Record totient values φ(m) < φ(n) ∀ m < n => n prime |
| 76 | `mo-44865` | `oma_statements` | 45 | 0.5 | Number Theory | Already-merged statement: Largely composite iff fully composite |
| 77 | `mo-450771` | `oma_statements` | 45 | 0.5 | Number Theory | Already-merged statement: n! + 1 = k(k+1)/2 => n! + 1 = 3 |
| 78 | `mo-480766` | `oma_statements` | 45 | 0.5 | Diophantine | Already-merged statement: Infinitely many integer solutions to x^4 + y^3 + z^2 + 1 = 0 |
| 79 | `mo-490792` | `extra3` | 45 | 0.5 | Number Theory | Is n^6 + 6^n composite for all odd n > 1? |
| 80 | `mo-491716` | `extra3` | 45 | 0.5 | Finite Fields / Polynomials | Irreducibility of x^{(p^p-1)/(p-1)} - x - 1 over GF(p) |
| 81 | `mse-16887` | `oma_statements` | 45 | 0.5 | Diophantine | Already-merged statement: Positive integer solutions to x^4 + y^4 + 1 = z^2 |
| 82 | `mse-1803721` | `oma_statements` | 45 | 0.5 | Number Theory | Already-merged statement: n^2 | 3^n + 2^n + 1 (n > 1) => n = 3 |
| 83 | `mse-3219050` | `oma_statements` | 45 | 0.5 | Number Theory | Already-merged statement: 2^n - n and 2^n + n both prime => n ∈ {3, 9} |
| 84 | `mse-3336724` | `oma_statements` | 45 | 0.5 | Number Theory | Already-merged statement: Base-3 Fermat pseudoprime of form k^4 + 1 |
| 85 | `mse-3587363` | `oma_statements` | 45 | 0.5 | Number Theory | Already-merged statement: n! + k = a^b (k > 3, b ≥ 2) => n ≤ k |
| 86 | `mse-3897185` | `oma_statements` | 45 | 0.5 | Number Theory | Already-merged statement: (n-1)^n + n composite for n ≥ 4 |
| 87 | `mse-437110` | `oma_statements` | 45 | 0.5 | Number Theory | Already-merged statement: Odd square > 1 with decimal digits in {0, 1} |
| 88 | `mse-4887134` | `oma_statements` | 45 | 0.5 | Number Theory | Already-merged statement: 3·2^k + 1 prime iff 2^{3·2^k} ≡ 1 (mod 3·2^k + 1) |
| 89 | `mse-5154430` | `oma_statements` | 45 | 0.5 | Number Theory | Already-merged statement: Prime in (n^2, n^2 + (n+1)/2] for n ≠ 5 |
| 90 | `oeis-a064708` | `oma_statements` | 40 | 0.5 | Number Theory | Already-merged statement: No 9 consecutive integers with ω(m+i) = 2 |
| 91 | `oeis-a072177` | `oma_statements` | 40 | 0.5 | Number Theory | Already-merged statement: No factorial has exactly 34 digit-3s |
| 92 | `oeis-a072208` | `oma_statements` | 40 | 0.5 | Number Theory | Already-merged statement: No factorial has exactly 54 digit-8s |
| 93 | `oeis-a072220` | `oma_statements` | 40 | 0.5 | Number Theory | Already-merged statement: No factorial has exactly 11 digit-9s |
| 94 | `oeis-a074987` | `oma_statements` | 40 | 0.5 | Number Theory | Already-merged statement: Every n ≥ 1 has totient twin m ≠ n, m ≤ 2n |
| 95 | `oeis-a152763` | `oma_statements` | 40 | 0.5 | Combinatorics | Already-merged statement: d(C_{2^k - 1}) < d(C_{2^k - 2}) for k ≥ 3 |
| 96 | `oeis-a242425` | `oma_statements` | 40 | 0.5 | Number Theory | Already-merged statement: Square k^2 < p whose modular inverse mod p is prime |
| 97 | `oeis-a320572` | `oma_statements` | 40 | 0.5 | Number Theory | Already-merged statement: Smallest multiple containing all nonzero digits ≤ 15 |
| 98 | `oeis-a340462` | `oma_statements` | 40 | 0.5 | Number Theory | Already-merged statement: No primitive Pythagorean triple of triangular numbers |
| 99 | `oeis-a347228` | `oma_statements` | 40 | 0.5 | Number Theory | Already-merged statement: Dirichlet inverse of gcd(σ(n), ψ(n)) has no zeros |
| 100 | `oeis-a402459` | `oma_statements` | 40 | 0.5 | Number Theory | Already-merged statement: Base-3 {0,1} square whose digit-increment is square |
