<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Build Standard v1.2.0 Deviations (`DEVIATIONS.md`)

All deviations from optional or domain-specific Build Standard v1.2.0 items are explicitly justified below under Rule `R8`:

| Item | Tier / Applicability | Status | Justification |
| :--- | :--- | :--- | :--- |
| `A34`, `B21` | `service = false` | N/A | Offline deterministic verification & research repository; runs no daemon, network socket, or long-running server. |
| `A36` | `deployed = false` | N/A | Static archival research repo + GitHub Pages static summary; no production service deployment or rollback target. |
| `A38` | `ui = false` | N/A | CLI/proof verification artifact (minimal static summary page under `docs/site/index.html` only). |
| `A45` | `personal_data = false` | N/A | Processes zero personal data, telemetry, or user credentials. |
| `B19` | `concurrent = false` | N/A | All Lean kernels and computational verifiers execute deterministically single-threaded. |
| `B23`, `B25` | `formal` (TLA+ / Kani) | Deferred | Formal core is machine-checked directly across 6 independent Lean 4.35.0 kernels (stronger than bounded model checking); Safe Rust core uses `#![forbid(unsafe_code)]`, and ISO C11/C++20/ASM engines are cross-checked over 100,000 differential trials plus ASan/UBSan in CI. |
| `B33` | `ml = false` | N/A | No machine-learning models are trained, fine-tuned, or evaluated. |
| `A19` | `public` (GitHub About) | Manual | GitHub repository description and topics are set via GitHub UI / `gh repo edit` upon publication. |
