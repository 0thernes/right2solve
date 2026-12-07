# Academic Corrigendum Correspondence — `arXiv:2207.09757` (Lemma `lem-conv2`)

**To:** Prof. Rafael Vazquez, Dr. Jing Zhang, Prof. Jie Qi, and Prof. Miroslav Krstic  
**From:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`)  
**Subject:** Polite Corrigendum Note & Machine-Checked Repair for Lemma `lem-conv2` in `arXiv:2207.09757`

Dear Professors Vazquez, Zhang, Qi, and Krstic,

I am writing with a brief, constructive mathematical note regarding Lemma `lem-conv2` (subsection *"Proof of analyticity for odd dimension"*) of your paper *"Output Feedback Control of Radially-Dependent Reaction-Diffusion PDEs on Balls of Arbitrary Dimensions"* (`arXiv:2207.09757`).

During an independent formal-verification audit of community formalizations on Left to Solve (`arxiv-2207.09757`, where PR #207018 noted a single numerical counterexample at $N=1, i=4, j=3$: $|L(\frac{3}{2}, 4, 3)| = 924 > 594 = |L(\frac{3}{2}, 4, 2)|$), I formally investigated the exact global behavior of $|L(N + \tfrac{1}{2}, i, j)|$ for all $N, i \in \mathbb{N}$ with $i > 2N + 1$.

The good news is that the discrepancy is a clean off-by-one shift in the peak index and **does not affect your downstream analyticity or control conclusions once repaired**:

1. **Exact Step Identity (all $j \ge N$):**
   $$(i - j)(2i - 2j + 2N + 1) - (j + 1)(2j + 1 - 2N) = (i + 1)(2i + 2N - 1 - 4j).$$
2. **Universal Off-by-One Shift:** Because $2i + 2N - 1 - 4j$ is strictly positive whenever $j \le j^* = \lfloor(i - 1 + N)/2\rfloor$ and strictly negative whenever $j \ge j^* + 1 = \lfloor(i + 1 + N)/2\rfloor$ (and $|L(j+1)| > |L(j)|$ holds strictly for all $0 \le j < N$ as well), the sequence $j \mapsto |L(N+\tfrac{1}{2}, i, j)|$ is **strictly unimodal** over $0 \le j \le i$ with **unique global maximum** at
   $$j_{\max} = j^* + 1 = \left\lfloor \frac{i + 1 + N}{2} \right\rfloor.$$
   In particular, $|L(j^*)| < |L(j^* + 1)|$ holds for every admissible pair $(N, i)$ with $i > 2N + 1$.

Both the universal refutation of $j^*$ and the complete repaired strict-unimodality theorem at $j_{\max} = \lfloor(i + 1 + N)/2\rfloor$ have been machine-checked from scratch in zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 (`lean/LtsEpistemic/Link4_HypergeometricPeakErratum.lean`) and verified across six independent Lean kernels.

I hope this exact repair is helpful if you prepare a revised version or corrigendum. Please let me know if I can provide the Lean module or LaTeX proof snippet directly.

With respect and best regards,

**Alexander Stephen Donahue**  
Independent Researcher, Spokane, WA, USA  
ORCID: `0009-0006-8168-9648` · `0_0@0thernes.art`
