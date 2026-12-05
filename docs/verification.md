# Verification Ladder (`docs/verification.md`)

Maps every Build Standard v1.2.0 `B01`–`B45` verification item (`P7.01`) to its exact artifact/command and honest current status. Items marked `n/a` state why they do not apply; remaining open items resolve across Tasks 2–9.

| Rung | Name | Applicability & Rationale | Planned / Active Artifact or Command | Task 1 Status |
|---|---|---|---|---|
| **B01** | Reproducible build from clean clone | Applicable | `just reproduce` (`build_datasets.py --verify-only`, `lake build`, `npm run build`, `npm test`) | `todo` (Tasks 2–7) |
| **B02** | Pinned toolchains and lockfiles | Applicable | `lean/lean-toolchain`, `web/package-lock.json`, Python dependency pins | `todo` (Tasks 2–4) |
| **B03** | Determinism checks | Applicable | Fixed-seed tests, `data/MANIFEST.sha256`, clean-room Tectonic PDF/arXiv checks | `todo` (Tasks 2, 7, 8) |
| **B04** | `CLAIMS.md` ledger | Applicable | [`CLAIMS.md`](../CLAIMS.md) (`C01`–`C12` seeded `unverified`) | **done** |
| **B05** | Falsifiable tests per claim | Applicable | `tests/test_datasets_and_oracle.py`, `lean/`, `web/tests/*.test.ts`, `e2e.spec.ts` | `todo` (Tasks 2–6) |
| **B06** | Negative tests | Applicable | HTTP `400` Zod rejections, Lean negative `sorry` tamper test, manifest tamper test | `todo` (Tasks 2–4) |
| **B07** | Regression test per fixed bug | Applicable | Added alongside bug fixes across Tasks 2–8 | `todo` |
| **B08** | Golden and snapshot tests | Applicable | `data/MANIFEST.sha256`, Playwright visual inspections | `todo` (Tasks 2, 6) |
| **B09** | Contract and API tests | Applicable (`api: true`) | [`api/openapi.yaml`](../api/openapi.yaml) + `web/tests/api.test.ts` + Zod schemas | `todo` (Task 4) |
| **B10** | Property-based tests | Applicable | Exhaustive simplex + property checks (`verify_scoring_oracle.py` & `scoring.test.ts`) | `todo` (Tasks 2, 4) |
| **B11** | Differential testing | Applicable | Lean 4.35.0 vs Python `fractions.Fraction` vs TS `scoring.ts` parity tests | `todo` (Tasks 2–4) |
| **B12** | Reference implementation oracle | Applicable | `scripts/verify_scoring_oracle.py` (`fractions.Fraction` exact oracle) | `todo` (Task 2) |
| **B13** | Mutation testing | Applicable | Mutation tests against scoring/dataset invariants | `todo` (Task 8) |
| **B14** | Metamorphic testing | Applicable | `build_datasets.py --verify-only` idempotence & monotonic weight invariants | `todo` (Task 2) |
| **B15** | Fuzzing | **n/a** (`native: false`) | Zero native C/C++/asm code in repository | **n/a** |
| **B16** | Sanitizers and runtime checkers | **n/a** (`native: false`) | Zero native C/C++/asm code in repository | **n/a** |
| **B17** | Static analysis & linters (report-only) | Applicable | `eslint`, `ruff`, Lean `--wfail`, zero-LLC check | `todo` (Tasks 2–4, 8) |
| **B18** | Strict type checking | Applicable | `tsc --noEmit` (`strict`, `noUncheckedIndexedAccess`, `exactOptionalPropertyTypes`) + Lean kernel | `todo` (Tasks 3–4) |
| **B19** | Concurrency & race testing | Applicable (`concurrent: true`) | Parallel passive probes + timeout abort race tests (`api.test.ts`) | `todo` (Task 4) |
| **B20** | Numeric stability | Applicable (`numeric: true`) | Pure integer-tenths & `Nat.log2` arithmetic (zero float drift) | `todo` (Tasks 2–4) |
| **B21** | Failure injection | Applicable (`service: true`) | Mocked `AbortError`, HTTP `500`, `403`, HTML error tests on `pollLiveDelta` | `todo` (Task 4) |
| **B22** | Formal specification & proof | Applicable (`formal: true`) | `lean/Right2SolveScoring/*.lean` (`[propext, Quot.sound]`, `0` `Classical.choice`) | `todo` (Task 3) |
| **B23** | Design model checking | **n/a** | Stateless read-only showcase & API; no distributed state protocol | **n/a** |
| **B24** | Verified implementation language | Applicable (`formal: true`) | Lean 4.35.0 core spec (`ADR-0003`) + differential TS parity | `partial` (Task 3) |
| **B25** | Bounded model checking | **n/a** | No unsafe C/systems code; TypeScript, Python, and Lean only | **n/a** |
| **B26** | Honest benchmarks | Applicable (`perf: true`) | Measured API payload bytes & live vs pinned TTFB metrics | `todo` (Tasks 2, 4, 6) |
| **B27** | Performance tracking over time | Applicable (`perf: true`) | Report-only CI payload & build-timing telemetry | `todo` (Task 8) |
| **B28** | Controls & multiple seeds | Applicable (`experimental: true`) | Deterministic seeds in property/dataset checks | `todo` (Tasks 2, 4) |
| **B29** | Significance testing | Applicable (`experimental: true`) | Exact ledger proportion bounds and cross-entity audits | `todo` (Task 2) |
| **B30** | Effect sizes & confidence intervals | Applicable (`experimental: true`) | Exact scaled integer ratios and simplex dominance intervals | `todo` (Tasks 2–3) |
| **B31** | Multiple-comparison correction | Applicable (`experimental: true`) | Domain-partitioned single-label Rule R7 methodology | `todo` (Task 2) |
| **B32** | Pre-registration of hypotheses | Applicable | Pre-registered in `docs/plan/kill-criteria.md` & `CLAIMS.md` | `todo` (Task 8) |
| **B33** | ML evaluation on held-out data | **n/a** (`ml: false`) | Zero ML models trained or evaluated | **n/a** |
| **B34** | AI hallucination & regression evals | **n/a** (`ai: false`) | Zero runtime AI model calls | **n/a** |
| **B35** | Security scanning (report-only) | Applicable | `.gitleaks.toml` + `osv-scanner` in CI (Task 8) | `partial` |
| **B36** | Threat model | Applicable | [`docs/threat-model.md`](threat-model.md) | **done** |
| **B37** | Release hashes & checksums | Applicable | `CHECKSUMS.sha256`, `MANIFEST.sha256` | `todo` (Tasks 2, 7, 8) |
| **B38** | Build provenance & attestations | Applicable | SLSA `attest-build-provenance` + DigiCert `.tsr` + OTS `.ots` | `todo` (Task 8) |
| **B39** | Data checksums & versioning | Applicable | `data/MANIFEST.sha256` & `data/RAW_EVIDENCE_MANIFEST.sha256` | `todo` (Task 2) |
| **B40** | Audit trail | Applicable | `REPLICATION.md` log & CI run receipts | `todo` (Tasks 8–9) |
| **B41** | Limitations & real-vs-metaphor | Applicable | [`LIMITATIONS.md`](../LIMITATIONS.md) | **done** |
| **B42** | What would prove us wrong | Applicable | [`CLAIMS.md`](../CLAIMS.md) `Refuted if` column | **done** |
| **B43** | Replication protocol | Applicable | [`REPLICATION.md`](../REPLICATION.md) | **done** |
| **B44** | Independent replication | Applicable (`public: true`) | External replication table in `REPLICATION.md` post-release | `todo` |
| **B45** | Peer and red-team review | Applicable | Task 1–9 SDD review logs & red-team audit | `todo` |
