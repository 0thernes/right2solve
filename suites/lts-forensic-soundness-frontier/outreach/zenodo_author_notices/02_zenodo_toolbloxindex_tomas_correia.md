<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Archival Integrity Notice Regarding LeftToSolve Zenodo Preprints (`Toolbloxindex`)

**To:** Tomás Correia (`Toolbloxindex`)
**From:** Alexander Stephen Donahue (Independent Researcher, ORCID `0009-0006-8168-9648`, `0_0@0thernes.art`)
**Audit Date / Pinned Commit:** 2026-12-06 (`open-math-agents@bbebac7841fa8e91f9b06d5bbee40d0da6b72319`)

Dear Tomás,

During a commit-pinned DataCite Zenodo census (`1,146` Zenodo DOIs referencing LeftToSolve / `open-math-agents`, archived with SHA-256 verification in `data/forensic_audit/datacite_lts_zenodo_snapshot.json`), we observed that **28 of the 49** most recent LeftToSolve-affiliated Zenodo DOIs under `Toolbloxindex` reference Lean proof paths or statements that are currently absent from `open-math-agents` `HEAD` (`bbebac78`). (A similar drift affects `24 / 37` recent records under `litangking`/`h1neolzr7f`.)

Because Zenodo DOIs are immutable scholarly records, we constructively recommend:
1. Pinning every future Zenodo deposit to an exact 40-character git commit SHA (rather than mutable `blob/main/...` links) and attaching the exact `.lean` source file + `#print axioms` output directly inside the Zenodo deposit bundle.
2. Adding a brief Zenodo metadata update / retraction note on records whose corresponding proofs were later withdrawn or superseded in `open-math-agents`.

Our reproducible census snapshot is archived at `https://github.com/0thernes/lts-forensic-soundness-frontier`.

Best regards,
Alexander Stephen Donahue
