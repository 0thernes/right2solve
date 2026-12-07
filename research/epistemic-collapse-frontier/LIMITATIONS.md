# Explicit Limitations & Epistemic Boundaries (`LIMITATIONS.md`)

In strict accordance with Build Standard v1.2.0 (`R5`–`R6`) and Defensible Independent AI Research Playbook v1.3, we explicitly delimit what this work does **NOT** claim:

1. **Not Peer Reviewed:** The monograph [Donahue_2026_lts_epistemic_collapse_frontier.pdf](dist/Donahue_2026_lts_epistemic_collapse_frontier.pdf) is an independent preprint (v1.0.0) and has not undergone formal journal peer review.
2. **Zero Grand Open Conjectures Retired (`0 / 2,000`):**
   - **Link 1:** We formally refute the asymmetric LTS formalization of `arxiv-2609.27384` and prove universal discrete upper-triangular identifiability (`n : Nat`), but continuous-measure Conjecture 4.9 of Jiarui Qi on `[0, 1]` remains **open**.
   - **Link 2:** We prove universal prime-free `CLDimLT R[X] (n+1) → CLDimLT R n` for every commutative ring `R` and exact prime-free `dim_CL(F[X]) = 1` for every discrete field `F`, but the general prime-free Noetherian upper bound `dim(R[X]) ≤ dim(R) + 1` over arbitrary higher-dimensional Noetherian rings remains outside this suite.
   - **Link 3:** We prove $K(1)=1$ and Kunisky's universal all-depths $K(2^d) \ge (1+\sqrt{2}) - 2^{-(d-1)/2}$ lower bound in exact $\mathbb{Z}[\sqrt{2}]$, but determining the optimal Komlós constant $K^* \in [1+\sqrt{2}, 6.9013)$ remains **open**.
   - **Link 4:** Our universal refutation and exact repair of `lem-conv2` in `arXiv:2207.09757` is a literal exact match and **corrigendum** (Severity Tier 2) to the published lemma; it does not claim that the paper's downstream PDE control theorem fails once $j^*$ is replaced by $j_{\max} = \lfloor(i+1+N)/2\rfloor$.
3. **Classical & Quantum-Simulator Oracles Are Outside the Lean Trust Base:**
   - Safe Rust, Zig, ISO C11, C++20 `constexpr`, x86-64 Assembly, Eshkol R7RS Scheme, Moonlab WASM, QGTL C11, and QRNG C11 are independent **classical computational differential checks** strictly outside the Lean 4.35.0 kernel trust base.
   - No physical quantum hardware or quantum entropy source is used: Moonlab runs as a classical CPU WASM simulator, QGTL runs classical double-precision differential geometry, and QRNG runs deterministic 64-bit classical integer mixing.
   - No prebuilt Eshkol / R7RS Scheme binary was present on the host PATH; `eshkol/verify_epistemic.esk` was verified for balanced S-expression structure and top-level form count, not runtime execution.
4. **Live API Availability Caveat (2026-12-07T08:38Z):**
   - `https://lefttosolve.com/api/solved` returned HTTP `503 Service Unavailable` during live probing on `2026-12-07T08:38Z`. Accordingly, the 42,934-row / 1,202,593-point ledger totals come from the frozen 2026-12-06 snapshot cross-filtered against live 2026-12-07 `703e2bea` `open_review.json` and `community_review.json`. All other endpoints (`api/stats`, `wiki.lefttosolve.com/api/info`, GitHub `703e2bea`) returned live HTTP `200 OK`.
5. **AI Assistance Disclosure:** AI coding assistants were used under human direction to draft Lean proofs, differential test harnesses, scripts, and LaTeX prose; every formal theorem was independently rechecked by all 6 Lean 4.35.0 kernels with live tamper rejection.
