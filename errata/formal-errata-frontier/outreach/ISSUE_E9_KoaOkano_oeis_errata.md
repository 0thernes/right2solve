<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Title: Erratum Notice (E9): 8 OEIS proofs listed here were flagged as specification-invalid upstream in `lefttosolve2/open-math-agents`

Hello `@KoaOkano`,

Thank you for sharing `Theorems-My-Chat-PRoved` openly! While conducting a cross-repository errata audit of `lefttosolve2/open-math-agents` (commit `bbebac7841fa8e91f9b06d5bbee40d0da6b72319`), we noticed that eight OEIS entries mirrored or showcased in this repository have since been flagged upstream in `open-math-agents` review metadata as relying on flawed or restatement statements:

- `A085928`
- `A093454`
- `A168494`
- `A219520`
- `A219687`
- `A299017`
- `A326390`
- `A328279`

Adding brief erratum/status tags next to these eight entries in the README would help readers distinguish genuinely sound Lean 4 results from statements later invalidated upstream. Full audit provenance is documented in `https://github.com/0thernes/lts-formal-errata-frontier`.

Best regards,  
Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`)
