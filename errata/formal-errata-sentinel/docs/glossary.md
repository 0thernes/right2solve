# Glossary

- **Block-Laplacian $M(A)$:** The $2n \times 2n$ matrix $\bigl(\begin{smallmatrix} B-A & -A \\ A-B & D \end{smallmatrix}\bigr)$ of MathOverflow 107437, where $B = \operatorname{diag}(A\mathbf{1})$ and $D = \operatorname{diag}(A^T\mathbf{1})$.
- **Cauchy-Sturm-Hermite-Biehler Classifier:** Exact symbolic root-counting algorithm over $\mathbb{Q}[y]$ separating open-RHP, pure-imaginary, and open-LHP eigenvalues using Euclidean GCD and Cauchy indices with zero floating-point arithmetic.
- **Non-Monotone Chord-Girth Stabilization & Transpose Isospectrality:** For every digraph $A$, $S M(A^T) S^{-1} = \Sigma (S M(A) S^{-1})^T \Sigma^{-1}$ proves exact transpose isospectrality $\det(\lambda I_{2n} - M(A^T)) = \det(\lambda I_{2n} - M(A))$. On $C_5$, adding a girth-$2$ ($0\to 4$) or girth-$4$ ($0\to 2$) chord leaves $2$ open-LHP eigenvalues, while ONLY the girth-$3$ chord ($0\to 3$, cycles $\{3,5\}$) uniquely stabilizes all $9$ nonzero eigenvalues into the open RHP.
- **CVD (Coordinated Vulnerability Disclosure):** Responsible private reporting of security/soundness vulnerabilities to maintainers prior to public disclosure.
- **Palomar Interface:** Strict separation of `Definitions.lean`, `Challenge.lean` (obligations), `Solution.lean` (proofs), and `VerifyAxioms.lean` (axiom audit).
