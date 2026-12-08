# Task runner for 0thernes/right2solve (Build Standard A31, A36, B01).
# Plain CLI commands behind each recipe work without `just` as well.
# No recipe installs git hooks or gates commits/pushes (Hard Rule R1).

set shell := ["bash", "-euo", "pipefail", "-c"]
set windows-shell := ["bash", "-euo", "pipefail", "-c"]

# List recipes
default:
    @just --list

# Install pinned toolchains and dependencies
setup:
    cd web && npm ci
    cd lean && lake build --wfail

# Verify derived forensic datasets and exact Python rational oracle
data:
    python3 scripts/build_datasets.py --verify-only
    python3 scripts/verify_scoring_oracle.py

# Rebuild the findings table, the LTS drop-in manifest, and check README numbers
findings:
    python3 scripts/build_findings.py
    python3 scripts/render_readme.py --check

# Reject sorry, admit, native_decide, and custom axioms in proof modules
hygiene:
    python3 scripts/lean_hygiene.py

# Build and kernel-verify Lean 4.35.0 formal proofs + README axiom parity
lean:
    cd lean && lake build --wfail && lake env leanchecker --fresh Right2SolveScoring && lake env lean VerifyAxioms.lean
    python3 scripts/check_readme_axioms.py

# Run all automated tests (Python oracle/dataset + Lean axioms + Web Vitest + Playwright E2E)
test:
    python3 -m pytest tests/test_datasets_and_oracle.py -v
    cd lean && lake build --wfail && lake env lean VerifyAxioms.lean
    python3 scripts/check_readme_axioms.py
    cd web && npm test && npx playwright test

# Run report-only linters, strict Next/TS typecheck, and zero-LLC hygiene check
lint:
    cd web && npm run typecheck && npm run lint
    @echo "Checking zero unformed LLC claims..."
    @! grep -rnE "0thernes[[:space:]]+LLC" --exclude-dir=.git --exclude-dir=.superpowers --exclude-dir=superpowers --exclude-dir=node_modules --exclude-dir=.next --exclude-dir=.lake --exclude-dir=.venv --exclude-dir=venv --exclude=justfile --exclude=ci.yml .

# Build production web application (deterministic pinned passive probes)
build:
    cd web && LTS_PROBE_DISABLED=1 npm run build

# Compile publication-grade AMS-LaTeX white paper via Tectonic
paper:
    mkdir -p paper/build
    tectonic -X compile paper/main.tex --outdir paper/build --keep-intermediates --keep-logs

# Verify SHA-256 checksums and manifest parity
checksums:
    cmp -s CHECKSUMS.sha256 MANIFEST.sha256
    sha256sum -c CHECKSUMS.sha256
    cd data && sha256sum -c MANIFEST.sha256

# Clean-clone verification from data through formal proofs, web build, tests, and checksums
reproduce: data lean lint build test checksums
    @echo "Clean-clone reproduction completed."

# Score repository against Build Standard v1.2.0 (report-only)
audit *ARGS:
    @if command -v pwsh >/dev/null 2>&1; then pwsh -File scripts/Audit-Repo.ps1 {{ARGS}}; else bash scripts/audit-repo.sh . {{ARGS}}; fi

# Deploy web/ to Vercel production (interactive CLI auth required; never stores raw tokens)
deploy:
    cd web && npx vercel --prod

# Instant one-command production rollback on Vercel (A36 / P8.10)
rollback:
    cd web && npx vercel rollback
