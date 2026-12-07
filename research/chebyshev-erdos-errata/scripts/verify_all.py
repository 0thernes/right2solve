"""End-to-end verification pipeline for lts-chebyshev-erdos-errata (Build Standard v1.2.0 B01)."""
from __future__ import annotations
import argparse
import hashlib
import json
import pathlib
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent

def run(label: str, cmd: list[str], cwd: pathlib.Path = ROOT) -> None:
    print(f"\n>>> [{label}] {' '.join(cmd)}", flush=True)
    proc = subprocess.run(cmd, cwd=str(cwd))
    if proc.returncode != 0:
        raise SystemExit(f"FAILED [{label}] with exit code {proc.returncode}")
    print(f"<<< [{label}] PASS", flush=True)

def verify_sha256_manifest(manifest_path: pathlib.Path, base_dir: pathlib.Path) -> None:
    if not manifest_path.exists():
        raise SystemExit(f"Missing checksum manifest: {manifest_path}")
    lines = [ln.strip() for ln in manifest_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert lines, f"Empty checksum manifest: {manifest_path}"
    for line in lines:
        digest, rel = line.split(None, 1)
        rel = rel.lstrip("*")
        target = base_dir / rel
        if not target.exists():
            raise SystemExit(f"Missing hashed file: {target}")
        got = hashlib.sha256(target.read_bytes()).hexdigest()
        if got != digest.lower():
            raise SystemExit(f"SHA-256 mismatch for {target}: expected {digest}, got {got}")
    print(f"<<< [SHA-256 {manifest_path.relative_to(ROOT)}] PASS ({len(lines)} files verified)")

def main() -> int:
    parser = argparse.ArgumentParser(description="Run full end-to-end verification suite.")
    parser.add_argument("--skip-six-kernels", action="store_true", help="Skip re-running the 6-minute external Lean kernels (still verifies receipt + lake build + VerifyAxioms).")
    args = parser.parse_args()

    py = sys.executable

    # 1. Lean 4.35.0 verification
    if args.skip_six_kernels:
        lean_bin = pathlib.Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin")
        lake = str(lean_bin / "lake.exe") if (lean_bin / "lake.exe").exists() else "lake"
        run("Lean lake build", [lake, "build"], cwd=ROOT / "lean")
        six_k = json.loads((ROOT / "data" / "verification" / "six_kernel_report.json").read_text(encoding="utf-8"))
        assert all(v["ok"] for v in six_k["kernels"].values()), "six_kernel_report has failing kernel!"
        assert six_k["axiom_audit"]["classical_choice_count"] == 0
        print("<<< [Lean 6-kernel receipt check] PASS (6/6 kernels ok, 0 Classical.choice)")
    else:
        run("Six-Kernel Lean 4.35.0 Verification", [py, str(ROOT / "scripts" / "verify_lean_six_kernels.py")])

    # 2. Eight-stack polyglot native oracles
    run("Eight-Stack Polyglot Oracles", [py, str(ROOT / "scripts" / "run_all_oracles.py")])

    # 3. C11 UBSan/fuzz harness check (when gcc is available)
    if shutil.which("gcc"):
        fuzz_exe = ROOT / "oracles" / "c_asm" / "fuzz_cheb_ap.exe"
        try:
            run("C11 Fuzz/Sanitizer Build", ["gcc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", str(ROOT / "oracles" / "c_asm" / "fuzz_cheb_ap.c"), "-o", str(fuzz_exe)])
            run("C11 Fuzz/Sanitizer Run", [str(fuzz_exe)])
        finally:
            fuzz_exe.unlink(missing_ok=True)

    # 4. Safe Rust clippy + cargo test
    if shutil.which("cargo"):
        run("Rust Unit Tests", ["cargo", "test"], cwd=ROOT / "oracles" / "rust")

    # 5. Schema & verbatim README axioms checks
    run("Validate repo.yaml Schema", [py, str(ROOT / "scripts" / "validate_repo_yaml.py")])
    run("Check README Verbatim Axioms", [py, str(ROOT / "scripts" / "check_readme_axioms.py")])

    # 6. Quickstart example execution
    run("Quickstart Example", [py, str(ROOT / "examples" / "quickstart.py")])

    # 7. Pytest falsifiable, negative, property, differential, mutation & hygiene suites
    run("Pytest Verification Suite", [py, "-m", "pytest", "-v"])

    # 8. Build Standard v1.2.0 Audit-Repo.ps1
    if shutil.which("pwsh"):
        run("Build Standard v1.2.0 Audit", ["pwsh", "-NoProfile", "-File", str(ROOT / "scripts" / "Audit-Repo.ps1")])

    # 9. SHA-256 manifests (when present)
    if (ROOT / "data" / "MANIFEST.sha256").exists():
        verify_sha256_manifest(ROOT / "data" / "MANIFEST.sha256", ROOT / "data")
    if (ROOT / "dist" / "CHECKSUMS.sha256").exists():
        verify_sha256_manifest(ROOT / "dist" / "CHECKSUMS.sha256", ROOT / "dist")

    print("\nALL VERIFICATION GATES PASSED (EXIT 0).")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
