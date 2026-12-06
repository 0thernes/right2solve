# Verification Ladder (`docs/verification.md`)

Maps every Build Standard v1.2.0 `B01`–`B45` verification item (`P7.01`) to its exact artifact/command and honest pre-release status (synchronized with [`repo.yaml`](../repo.yaml) and [`CLAIMS.md`](../CLAIMS.md)). Items marked `n/a` state why they do not apply; strictly external/post-release items (`B44`, online SLSA execution, external peer review) remain honestly `todo` or `partial`.

| Rung | Name | Applicability & Rationale | Active Artifact or Command | Status |
|---|---|---|---|---|
| **B01** | Reproducible build from clean clone | Applicable | `just reproduce` (`build_datasets.py --verify-only`, `lake build --wfail`, `npm run typecheck && npm test && LTS_PROBE_DISABLED=1 npm run build`, `sha256sum -c CHECKSUMS.sha256`) | **done** |
| **B02** | Pinned toolchains and lockfiles | Applicable | `lean/lean-toolchain` (`v4.35.0`), `lean/lake-manifest.json`, `web/package-lock.json` | **done** |
| **B03** | Determinism checks | Applicable | LF-only `data/MANIFEST.sha256`, `CHECKSUMS.sha256`, fixed-seed property tests, byte-identical clean-room Tectonic XDV/PDF | **done** |
| **B04** | `CLAIMS.md` ledger | Applicable | [`CLAIMS.md`](../CLAIMS.md) (`C01`–`C12` closed for local verification; external public-release origins explicitly qualified) | **done** |
| **B05** | Falsifiable tests per claim | Applicable | `tests/test_datasets_and_oracle.py` (`8/8`), `lean/` (`48/48`), `web/tests/*.test.ts` (`19/19`), `web/tests/e2e.spec.ts` (`5/5`) | **done** |
| **B06** | Negative tests | Applicable | HTTP `400` zero-reflection Zod rejections, Python oracle `ValueError` bounds checks, `--verify-only` byte-tamper test, live Lean `sorry`/custom-axiom/false-theorem tamper tests | **done** |
| **B07** | Regression test per fixed bug | Applicable | Regression tests added for every fix round across the dataset, formal verification, web, and manuscript pipelines (CRLF/tracking, Palomar fragment, `normalizeWeights` overflow/tie, stream cancel, symmetric alias check, simplex `154,751`, scorecard SSR & OG/PDF E2E) | **done** |
| **B08** | Golden and snapshot tests | Applicable | `data/MANIFEST.sha256`, `CHECKSUMS.sha256`, `lean/AXIOMS_VERBATIM.txt` byte-parity guard, Playwright visual screenshot inspections | **done** |
| **B09** | Contract and API tests | Applicable (`api: true`) | [`api/openapi.yaml`](../api/openapi.yaml), `web/public/openapi.json`, strict Zod v4 schemas (`web/src/lib/schemas.ts`), `web/tests/api.test.ts` | **done** |
| **B10** | Property-based tests | Applicable | Exhaustive `154,751`-vector simplex check (`scripts/verify_scoring_oracle.py`) + 500-vector seeded property tests (`web/tests/scoring.test.ts`) | **done** |
| **B11** | Differential testing | Applicable | Bit-exact parity across Lean 4.35.0, Python `fractions.Fraction`, and TypeScript `web/src/lib/scoring.ts` on all 15 entities + boundary weights | **done** |
| **B12** | Reference implementation oracle | Applicable | `scripts/verify_scoring_oracle.py` (`fractions.Fraction` exact oracle) | **done** |
| **B13** | Mutation testing | Applicable | Live Lean `sorry`/axiom tamper gates & `--verify-only` byte-tamper checks; full Stryker/mutmut harness not added | `partial` |
| **B14** | Metamorphic testing | Applicable | Idempotent `build_datasets.py --verify-only` + kernel-proved monotonicity laws in `lean/Right2SolveScoring/Dominance.lean` | **done** |
| **B15** | Fuzzing | **n/a** (`native: false`) | Zero native C/C++/asm code in repository | **n/a** |
| **B16** | Sanitizers and runtime checkers | **n/a** (`native: false`) | Zero native C/C++/asm code in repository | **n/a** |
| **B17** | Static analysis & linters (report-only) | Applicable | `cd web && npm run lint` (`eslint .`), Lean `--wfail` + `linter.unusedVariables`/`deprecated`, zero-LLC hygiene check | **done** |
| **B18** | Strict type checking | Applicable | `cd web && npm run typecheck` (`next typegen && tsc --noEmit` with `strict`, `noUncheckedIndexedAccess`, `exactOptionalPropertyTypes`) + Lean 4.35.0 kernel | **done** |
| **B19** | Concurrency & race testing | Applicable (`concurrent: true`) | Parallel passive probes, `AbortController` timeouts, and exact `64 KiB` multi-chunk `ReadableStream` cancel test (`web/tests/api.test.ts`) | **done** |
| **B20** | Numeric stability | Applicable (`numeric: true`) | Pure integer-tenths & `Nat.log2` arithmetic across Lean, Python, and TypeScript (zero IEEE-754 drift) | **done** |
| **B21** | Failure injection | Applicable (`service: true`) | Mocked `AbortError`, HTTP `500`, Cloudflare `403`, truncated HTML, `LTS_PROBE_DISABLED=1` tests on `pollLiveDelta` & `pollWebForensics` | **done** |
| **B22** | Formal specification & proof | Applicable (`formal: true`) | `lean/Right2SolveScoring/*.lean`, `Challenge.lean`, `Solution.lean`, `VerifyAxioms.lean` (`48/48` theorems, `[propext, Quot.sound]`, `0` `Classical.choice`) | **done** |
| **B23** | Design model checking | **n/a** | Stateless read-only showcase & API; no distributed state protocol | **n/a** |
| **B24** | Verified implementation language | Applicable (`formal: true`) | Lean 4.35.0 zero-Mathlib kernel core (`ADR-0003`) verified across `6/6` local kernels (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) | **done** |
| **B25** | Bounded model checking | **n/a** | No unsafe C/systems code; TypeScript, Python, and Lean only | **n/a** |
| **B26** | Honest benchmarks | Applicable (`perf: true`) | Exact measured API payload sizes & passive TTFB recorded in `paper/main.tex` Table 9, `README.md`, and `data/web_forensics_baseline.json` | `partial` |
| **B27** | Performance tracking over time | Applicable (`perf: true`) | Report-only CI payload budget & test verification in `.github/workflows/ci.yml`; longitudinal time series begins post-release | `partial` |
| **B28** | Controls & multiple seeds | Applicable (`experimental: true`) | Fixed-seed PRNGs (`mulberry32(20261205)`, `mulberry32(777)`) in `web/tests/scoring.test.ts` + deterministic sorted datasets | **done** |
| **B29** | Significance testing | Applicable (`experimental: true`) | Exact ledger accounting conservation and defect-rate bounds proved in `lean/Right2SolveScoring/LedgerConservation.lean` and pytest | **done** |
| **B30** | Effect sizes & confidence intervals | Applicable (`experimental: true`) | Exact integer ratio (`83,325 > 3 * 26,840`), `min_margin = 500` across `154,751` vectors, sharp `wC = 50` vs `wC = 51` & `wC = 100` bounds | **done** |
| **B31** | Multiple-comparison correction | Applicable (`experimental: true`) | Domain-partitioned single-label Rule R7 methodology verified across all `52` findings (`test_audit_52_unique_single_class`) | **done** |
| **B32** | Pre-registration of hypotheses | Applicable | Pre-registered in `docs/plan/kill-criteria.md` and `CLAIMS.md` | `partial` |
| **B33** | ML evaluation on held-out data | **n/a** (`ml: false`) | Zero ML models trained or evaluated | **n/a** |
| **B34** | AI hallucination & regression evals | **n/a** (`ai: false`) | Zero runtime AI model calls | **n/a** |
| **B35** | Security scanning (report-only) | Applicable | `.gitleaks.toml` + report-only `npm audit` and secret/zero-LLC scan in `.github/workflows/ci.yml` | **done** |
| **B36** | Threat model | Applicable | [`docs/threat-model.md`](threat-model.md) | **done** |
| **B37** | Release hashes & checksums | Applicable | `CHECKSUMS.sha256` == `MANIFEST.sha256` (18 frozen artifacts) + `SHA256SUMS` verification in `.github/workflows/ci.yml` | **done** |
| **B38** | Build provenance & attestations | Applicable | DigiCert RFC 3161 TSA timestamp (`MANIFEST.sha256.tsr`) cryptographically verified locally via `openssl ts -verify` (`Verification: OK`) + `actions/attest-build-provenance@v2` wired in `.github/workflows/ci.yml`; online SLSA runs on push; `ots` CLI not installed locally (`MANIFEST.sha256.ots` not generated) | `partial` |
| **B39** | Data checksums & versioning | Applicable | `data/MANIFEST.sha256` & `data/RAW_EVIDENCE_MANIFEST.sha256` | **done** |
| **B40** | Audit trail | Applicable | `CLAIMS.md` receipts and `main` commit history; live GitHub Actions logs begin on push | `partial` |
| **B41** | Limitations & real-vs-metaphor | Applicable | [`LIMITATIONS.md`](../LIMITATIONS.md) | **done** |
| **B42** | What would prove us wrong | Applicable | [`CLAIMS.md`](../CLAIMS.md) `Refuted if` column | **done** |
| **B43** | Replication protocol | Applicable | [`REPLICATION.md`](../REPLICATION.md) | **done** |
| **B44** | Independent replication | Applicable (`public: true`) | External third-party replication table in `REPLICATION.md` (`todo` until independent external runs complete post-release) | `todo` |
| **B45** | Peer and red-team review | Applicable | Independent spec/code reviews and fix rounds completed across pre-release slices; external peer review pending post-release | `partial` |
