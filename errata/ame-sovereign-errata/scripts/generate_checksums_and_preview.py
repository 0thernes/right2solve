#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate Okabe-Ito 1280x640 social preview image and SHA-256 cryptographic manifests."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent.parent


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def make_social_preview() -> Path:
    audit = json.loads((ROOT / "data" / "lts_audit_metrics.json").read_text(encoding="utf-8"))
    six = json.loads((ROOT / "results" / "six_kernels_report.json").read_text(encoding="utf-8"))
    out = ROOT / "docs" / "media" / "social-preview.png"
    out.parent.mkdir(parents=True, exist_ok=True)

    fig = plt.figure(figsize=(12.8, 6.4), dpi=100, facecolor="#0F172A")
    ax = fig.add_axes([0, 0, 1, 1], facecolor="#0F172A")
    ax.axis("off")

    ax.text(0.045, 0.87, "LTS-ERRATA-AME-SOVEREIGN   |   v1.0.0", color="#56B4E9", fontsize=17, fontweight="bold", family="DejaVu Sans")
    ax.text(0.045, 0.74, "Formal Errata, Constructive Repairs & OpenQuantumProblem35 Proofs", color="#F8FAFC", fontsize=19.2, fontweight="bold", family="DejaVu Sans")
    ax.text(0.045, 0.64, "Commit-pinned 3-site Left to Solve audit (9db35619)  •  Zero-Mathlib Lean 4.35.0  •  6 Independent Kernels", color="#CBD5E1", fontsize=13.5, family="DejaVu Sans")

    n_thm = six["stats"]["total_zero_mathlib_theorems"]
    n_proofs = f"{audit['proof_files_git_tree_total']:,}"
    cards = [
        ("6 / 6 KERNELS", f"{n_thm} Lean 4.35.0 Theorems", "lean • leanchecker • paranoid\ncon-leche • con-ron • nanoda\n26/36 zero Classical.choice", "#009E73"),
        ("8 / 8 MATHLIB", "4 Open OQP35 R1.H2 Steps", "ame_10_6 • ame_11_3\name_8_6 • ame_11_6\n+ 5 Non-Degen Repairs", "#56B4E9"),
        ("11 / 11 STACK", "Polyglot + Quantum Diff", "Rust • Zig • C11+UBSan • C++20\nx64 ASM • Moonlab • QGTL\nQRNG • Eshkol LLVM-JIT", "#E69F00"),
        ("3 x 1,000 PASS", f"{n_proofs} LTS Proofs Audited", "3,099 Confirmed • 2,167 Flagged\n11/11 Crossref DOIs\n11-p AMS-LaTeX Preprint", "#CC79A7"),
    ]
    for i, (hdr, sub, body, col) in enumerate(cards):
        x = 0.045 + i * 0.233
        rect = plt.Rectangle((x, 0.16), 0.215, 0.39, facecolor="#1E293B", edgecolor=col, linewidth=2.5)
        ax.add_patch(rect)
        ax.text(x + 0.014, 0.48, hdr, color=col, fontsize=14.5, fontweight="bold", family="DejaVu Sans")
        ax.text(x + 0.014, 0.40, sub, color="#F8FAFC", fontsize=11.5, fontweight="bold", family="DejaVu Sans")
        ax.text(x + 0.014, 0.21, body, color="#CBD5E1", fontsize=10.2, family="DejaVu Sans", linespacing=1.45)

    ax.text(0.045, 0.06, "Alexander Stephen Donahue  •  Independent Researcher, Spokane, WA, USA  •  ORCID 0009-0006-8168-9648  •  Apache-2.0 / CC-BY-4.0", color="#94A3B8", fontsize=11.2, family="DejaVu Sans")
    fig.savefig(out, dpi=100)
    plt.close(fig)
    return out


def make_checksums() -> None:
    # 1. data/MANIFEST.sha256
    data_dir = ROOT / "data"
    data_lines = [
        f"{sha256_file(p)}  {p.name}"
        for p in sorted(data_dir.iterdir())
        if p.is_file() and p.name != "MANIFEST.sha256"
    ]
    (data_dir / "MANIFEST.sha256").write_bytes(("\n".join(data_lines) + "\n").encode("utf-8"))

    # 2. Root SHA256SUMS (frozen dist deliverables + audit JSON)
    dist_targets = [
        "dist/Donahue_2026_LTS_Formal_Errata_and_AME_Frontier.pdf",
        "dist/arxiv_submission.tar.gz",
        "data/lts_audit_metrics.json",
        "results/six_kernels_report.json",
        "results/mathlib_bridge_report.json",
        "results/polyglot_stack_report.json",
        "results/crossref_verified_citations.json",
    ]
    sums_lines = [f"{sha256_file(ROOT / rel)}  {rel}" for rel in dist_targets if (ROOT / rel).exists()]
    (ROOT / "SHA256SUMS").write_bytes(("\n".join(sums_lines) + "\n").encode("utf-8"))


def main() -> int:
    img = make_social_preview()
    make_checksums()
    print(f"Wrote {img} ({img.stat().st_size} bytes), data/MANIFEST.sha256, and SHA256SUMS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
