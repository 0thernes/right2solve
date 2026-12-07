#!/usr/bin/env python3
"""Generate cryptographic SHA-256 manifests (SHA256SUMS, MANIFEST.sha256, data/MANIFEST.sha256)
and optionally attempt an RFC 3161 TSA timestamp on MANIFEST.sha256."""
from __future__ import annotations

import hashlib
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]

SKIP_DIRS = {
    ".git", ".lake", "target", "zig-out", ".zig-cache", "__pycache__",
    ".pytest_cache", "build", ".tmp_audit", "scratch",
}
SKIP_NAMES = {"SHA256SUMS", "MANIFEST.sha256", "lean_export.ndjson"}
SKIP_SUFFIXES = {".exe", ".obj", ".o", ".ndjson", ".pyc", ".tsr", ".tsq"}


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def collect_tracked_sources() -> list[pathlib.Path]:
    files: list[pathlib.Path] = []
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(ROOT)
        if any(part in SKIP_DIRS for part in rel.parts):
            continue
        if p.name in SKIP_NAMES or p.suffix.lower() in SKIP_SUFFIXES:
            continue
        if rel.as_posix() == "data/MANIFEST.sha256":
            continue
        files.append(p)
    return files


def main() -> int:
    # 1. data/MANIFEST.sha256 (B39)
    data_files = sorted(
        p for p in (ROOT / "data").rglob("*")
        if p.is_file() and p.name != "MANIFEST.sha256"
    )
    data_lines = [f"{sha256_file(p)}  {p.relative_to(ROOT / 'data').as_posix()}" for p in data_files]
    (ROOT / "data" / "MANIFEST.sha256").write_text("\n".join(data_lines) + "\n", encoding="utf-8")

    # 2. SHA256SUMS (release artifacts: frozen PDF, arXiv tarball, data snapshot, key reports, figures)
    release_targets = [
        ROOT / "dist" / "Donahue_2026_lts_causality_errata_frontier.pdf",
        ROOT / "dist" / "arxiv_submission.tar.gz",
        ROOT / "data" / "lts_dec7_2026_snapshot.json",
        ROOT / "results" / "six_kernels_report.json",
        ROOT / "results" / "lean_axioms.txt",
        ROOT / "results" / "all_oracles_summary.json",
        ROOT / "results" / "mutation_report.json",
        ROOT / "results" / "paper_build_report.json",
        ROOT / "patches" / "lint_py_ast_and_placeholder_fix.diff",
        ROOT / "patches" / "safe_arith_eval.py",
    ]
    rel_lines = []
    for p in release_targets:
        if not p.exists():
            print(f"FAIL: missing release artifact {p}", file=sys.stderr)
            return 1
        rel_lines.append(f"{sha256_file(p)}  {p.relative_to(ROOT).as_posix()}")
    (ROOT / "SHA256SUMS").write_text("\n".join(rel_lines) + "\n", encoding="utf-8")

    # 3. MANIFEST.sha256 (full repository manifest)
    all_files = collect_tracked_sources()
    manifest_lines = [f"{sha256_file(p)}  {p.relative_to(ROOT).as_posix()}" for p in all_files]
    manifest_path = ROOT / "MANIFEST.sha256"
    manifest_path.write_text("\n".join(manifest_lines) + "\n", encoding="utf-8")

    print(
        f"PASS: wrote data/MANIFEST.sha256 ({len(data_lines)} files), "
        f"SHA256SUMS ({len(rel_lines)} artifacts), "
        f"MANIFEST.sha256 ({len(manifest_lines)} files)."
    )

    # 4. Optional best-effort RFC 3161 TSA timestamp if openssl + curl reachable
    tsq_path = ROOT / "results" / "MANIFEST.sha256.tsq"
    tsr_path = ROOT / "results" / "MANIFEST.sha256.tsr"
    openssl_bin = "openssl"
    git_openssl = pathlib.Path(r"C:\Program Files\Git\usr\bin\openssl.exe")
    if git_openssl.exists():
        openssl_bin = str(git_openssl)
    try:
        r1 = subprocess.run(
            [openssl_bin, "ts", "-query", "-data", str(manifest_path), "-no_nonce", "-sha256", "-cert", "-out", str(tsq_path)],
            capture_output=True, text=True, timeout=10,
        )
        if r1.returncode == 0 and tsq_path.exists():
            r2 = subprocess.run(
                [
                    "curl", "-sS", "--max-time", "12",
                    "-H", "Content-Type: application/timestamp-query",
                    "--data-binary", f"@{tsq_path}",
                    "https://freetsa.org/tsr",
                    "-o", str(tsr_path),
                ],
                capture_output=True, text=True, timeout=15,
            )
            if r2.returncode == 0 and tsr_path.exists() and tsr_path.stat().st_size > 100:
                print(f"PASS: RFC 3161 TSA timestamp saved ({tsr_path.stat().st_size} bytes) -> results/MANIFEST.sha256.tsr")
            else:
                tsr_path.unlink(missing_ok=True)
                print("INFO: RFC 3161 TSA endpoint skipped (offline or unavailable).")
        tsq_path.unlink(missing_ok=True)
    except Exception as exc:
        tsq_path.unlink(missing_ok=True)
        tsr_path.unlink(missing_ok=True)
        print(f"INFO: RFC 3161 TSA skipped ({exc}).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
