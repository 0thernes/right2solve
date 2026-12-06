// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Task 5 clean smoke composition verifying Cyber-Crimson HUD, Lattice, and ORMEC build cleanly (Task 6 expands all 7 full routes).

import Link from "next/link";
import { HonestBoundaryBanner } from "@/components/hud/HonestBoundaryBanner";
import { KpiStrip } from "@/components/hud/KpiStrip";
import { SectionFrame } from "@/components/hud/SectionFrame";
import { KaTeXFormula } from "@/components/math/KaTeXFormula";
import { VerificationLatticeCanvas } from "@/components/three/VerificationLatticeCanvas";
import { getExplorerData, getScorecardData } from "@/lib/data-loader";
import { VOICE_COPY } from "@/lib/voice";

export default function HomeShellPage() {
  const scorecard = getScorecardData();
  const explorer = getExplorerData();
  const copy = VOICE_COPY.arena;

  return (
    <main id="main" className="mx-auto max-w-7xl space-y-8 px-4 py-8 sm:px-6 sm:py-10">
      <section className="hud-panel-crimson hud-reticle rounded-lg p-6 sm:p-8">
        <p className="font-mono text-[11px] font-semibold uppercase tracking-[0.18em] text-[#ff4d6d]">
          {copy.hero.eyebrow}
        </p>
        <h1 className="font-display hud-glow-text mt-2 text-3xl font-bold tracking-tight text-[#f5f2f0] sm:text-5xl">
          {copy.hero.headline}
        </h1>
        <p className="mt-3 max-w-3xl text-sm leading-relaxed text-[#cbd5e1] sm:text-base">
          {copy.hero.subheadline}
        </p>
        <div className="mt-5 flex flex-wrap gap-3">
          <Link
            href="/scorecard"
            className="rounded border border-[#ff4d6d] bg-[#dc143c] px-4 py-2 font-mono text-xs font-bold tracking-wider text-[#f5f2f0] transition-colors hover:bg-[#ff1e38]"
          >
            {copy.hero.primaryCta}
          </Link>
          <Link
            href="/audit"
            className="rounded border border-[#94a3b8]/35 bg-[#0b0b10] px-4 py-2 font-mono text-xs font-semibold tracking-wider text-[#f5f2f0] transition-colors hover:border-[#ff4d6d]/60"
          >
            {copy.hero.secondaryCta}
          </Link>
        </div>
      </section>

      <KpiStrip />

      <SectionFrame
        eyebrow="INTERACTIVE 6-KERNEL VERIFICATION LATTICE"
        title="0thernes 6-Kernel Fortress vs lefttosolve.com Point Cloud"
        subtitle="Click any of the 40 Tier-I paper nodes to inspect its commit-pinned repository and DOI, switch camera presets, or toggle between WebGL 3D and reduced-motion 2D SVG."
      >
        <VerificationLatticeCanvas papers={explorer.papers} />
      </SectionFrame>

      <KaTeXFormula id="dominance_theorem" />

      <HonestBoundaryBanner compact />

      <p className="font-mono text-[11px] text-[#94a3b8]">
        Entities verified: {scorecard.entities.length} · Benchmarks: {scorecard.benchmarks.length} ·
        Grand problems retired: {copy.honestBoundaries.grandProblemsRetired}
      </p>
    </main>
  );
}
