# Academic Correspondence — Prime-Free Coquand–Lombardi Formalization for MathOverflow 172350

**To:** Dr. Martin Brandenburg (author of MathOverflow Question 172350, *"A prime-free proof of $\dim(R[X]) = \dim(R) + 1$"*)  
**From:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`)  
**Subject:** Machine-Checked Zero-Choice, Prime-Free Coquand–Lombardi Polynomial Dimension Theorems (MO 172350)

Dear Dr. Brandenburg,

I am writing with a brief note concerning your MathOverflow question 172350 (*"A prime-free proof of $\dim(R[X]) = \dim(R) + 1$"*), which recently received a pending Lean 4 proof on Left to Solve (`mo-172350`, PR #143982).

In auditing PR #143982 (commit `703e2bea`), I noted that the submitted proof does not satisfy your prime-free requirement: because the Lean target was stated purely in `Prop`, PR #143982 translated the Coquand–Lombardi predicate back to Mathlib's `PrimeSpectrum` / `ringKrullDim` (using `Classical.choice` and prime ideals) and invoked `Polynomial.ringKrullDim_of_isNoetherianRing`.

To demonstrate genuine prime-free formalization in Lean 4.35.0 with **zero Mathlib, zero prime ideals, and zero `Classical.choice`** (verified across six independent Lean kernels in `lean/LtsEpistemic/Link2_CoquandLombardiPrimeFree.lean`), I have formally proved:
1. `cl_poly_down_universal`: For **every** commutative ring $R$ (with no Noetherian or domain hypothesis) and every $n \in \mathbb{N}$, $\mathrm{CLDimLT}(R[X], n + 1) \implies \mathrm{CLDimLT}(R, n)$ via the elementary coefficient projection $P \mapsto \mathrm{coeff}_{m_n}(P)$ on $[\mathrm{const}(r_0), \dots, \mathrm{const}(r_{n-1}), X]$.
2. `cl_poly_field_exact_dim_one`: For **every** discrete field $F$, constructive Euclidean factor-stripping and Bézout identities yield exact $\dim_{\mathrm{CL}}(F[X]) = 1 = \dim_{\mathrm{CL}}(F) + 1$ with zero prime ideals and zero `Classical.choice`.
3. `cl_prop_irrelevance_erases_method`: Formalizing why bare `Prop` statements cannot enforce prime-free methodology, together with a constructive `Type`-level `CLWitness`.

I am flagging the methodology bypass constructively on Left to Solve and wanted to share the prime-free formalization with you directly.

Best regards,

**Alexander Stephen Donahue**  
Independent Researcher, Spokane, WA, USA  
ORCID: `0009-0006-8168-9648` · `0_0@0thernes.art`
