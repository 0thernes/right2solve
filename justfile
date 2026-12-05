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
    @if [ -d web ] && [ -f web/package-lock.json ]; then (cd web && npm ci); else echo "web/ not initialized yet (planned Task 4)"; fi
    @if [ -d lean ]; then (cd lean && lake exe cache get || true); else echo "lean/ not initialized yet (planned Task 3)"; fi

# Build derived forensic datasets and verify SHA-256 manifest
data:
    python3 scripts/build_datasets.py --verify-only
    python3 scripts/verify_scoring_oracle.py

# Build and kernel-verify Lean 4.35.0 formal proofs
lean:
    cd lean && lake build --wfail && lake env leanchecker --fresh Right2SolveScoring && lake env lean VerifyAxioms.lean

# Run all automated tests (Python oracle/dataset + Lean axioms + Web Vitest + Playwright)
test:
    @if [ -f tests/test_datasets_and_oracle.py ]; then python3 -m pytest tests/ -v; fi
    @if [ -d lean ]; then (cd lean && lake build --wfail && lake env lean VerifyAxioms.lean); fi
    @if [ -d web ] && [ -f web/package.json ]; then (cd web && npm test); fi

# Run report-only linters and strict typechecks
lint:
    @if [ -d web ] && [ -f web/package.json ]; then (cd web && npx tsc --noEmit && npm run lint); fi
    @echo "Checking zero unformed LLC claims..."
    @! grep -rnE "0thernes[[:space:]]+LLC" --exclude-dir=.git --exclude-dir=.superpowers --exclude-dir=superpowers --exclude-dir=node_modules --exclude-dir=.next --exclude-dir=.lake --exclude-dir=.venv --exclude-dir=venv --exclude=justfile .

# Build production web application
build:
    cd web && npm run build

# Compile publication-grade AMS-LaTeX white paper via Tectonic
paper:
    tectonic -X compile paper/main.tex --outdir paper/build --keep-intermediates

# Clean-clone verification from data through formal proofs, web build, and tests
reproduce: data lean build test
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
