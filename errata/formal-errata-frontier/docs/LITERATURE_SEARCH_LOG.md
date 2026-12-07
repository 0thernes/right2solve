<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Literature & Primary-Source Search Log (`docs/LITERATURE_SEARCH_LOG.md`)

All primary mathematical references cited in `paper/references.bib` were verified live against the Crossref REST API (`scripts/verify_citations.py` -> `results/citation_verification.json`) on 2026-12-06:

| BibTeX Key | Verified DOI | Domain Link | Verification Method |
| :--- | :--- | :--- | :--- |
| `grohe2000locality` | `10.1145/343369.343386` | Link 1 (`E1`: Order-invariant FO logic) | Crossref REST API (`ACM TOCL 1(1), 112-130`) |
| `franke1989rational` | `10.1007/BF01393904` | Link 3 (`E4`: Manin Conjecture on Fano varieties) | Crossref REST API (`Invent. Math. 95, 421-435`) |
| `schanuel1979heights` | `10.24033/bsmf.1905` | Link 3 (`E4`: Heights in number fields / $\mathbb{P}^n(\mathbb{Q})$) | Crossref REST API (`Bull. SMF 107, 433-449`) |
| `peyre1995hauteurs` | `10.1215/S0012-7094-95-07904-6` | Link 3 (`E4`: Manin–Peyre constant) | Crossref REST API (`Duke Math. J. 79(1), 101-218`) |
| `lafforgue2002ktheorie` | `10.1007/s002220200213` | Link 4 (`E5`: Baum–Connes / Bost Conjecture) | Crossref REST API (`Invent. Math. 149, 1-95`) |
| `vinson2000holyhedra` | `10.1007/s004540010033` | Link 5 (`E6`: Existence of holyhedra) | Crossref REST API (`Discrete Comput. Geom. 24, 85-104`) |
| `renes2004sic` | `10.1063/1.1737053` | Link 7 (`E9`: SIC-POVMs) | Crossref REST API (`J. Math. Phys. 45(6), 2171-2180`) |
| `scott2004multipartite` | `10.1103/PhysRevA.69.052330` | Link 7 (`E9`: Scott average-purity entanglement measure) | Crossref REST API (`Phys. Rev. A 69(5), 052330`) |
| `zauner2011quantum` | `10.1142/S0219749911006776` | Link 7 (`E9`: Zauner's Conjecture / quantum designs) | Crossref REST API (`Int. J. Quantum Inf. 9(1), 445-507`) |
| `demoura2021lean4` | `10.1007/978-3-030-79876-5_37` | Verification Core (Lean 4 architecture) | Crossref REST API (`CADE-28, LNCS 12699, 625-635`) |
| `cliff1993dominance` | `10.1037/0033-2909.114.3.494` | Pre-registered PRNG control (Cliff's delta) | Crossref REST API (`Psychol. Bull. 114(3), 494-509`) |
| `holm1979simple` | *(Pre-DOI JSTOR 4615733)* | Pre-registered PRNG control (Holm–Bonferroni) | Standard statistical literature (`Scand. J. Stat. 6(2), 65-70`) |
| `lts_open_math_agents` | *(GitHub commit `bbebac78`)* | Audited upstream corpus | SHA-256 fixture verification (`20/20` files locked) |
