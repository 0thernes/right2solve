// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import {
  ArrowRight,
  BookOpen,
  Compass,
  Cpu,
  FileText,
  Scale,
  ShieldAlert,
  ShieldCheck,
} from "lucide-react";
import type { Metadata } from "next";
import Link from "next/link";
import { OrmecSimulator } from "@/components/charts/OrmecSimulator";
import { WarRoomExcerpts } from "@/components/home/WarRoomExcerpts";
import { HonestBoundaryBanner } from "@/components/hud/HonestBoundaryBanner";
import { KpiStrip, type KpiItem } from "@/components/hud/KpiStrip";
import { SectionFrame } from "@/components/hud/SectionFrame";
import { VoicePageHeader } from "@/components/hud/VoicePageHeader";
import { KaTeXFormula } from "@/components/math/KaTeXFormula";
import { VerificationLatticeCanvas } from "@/components/three/VerificationLatticeCanvas";
import { getAuditData, getExplorerData, getScorecardData } from "@/lib/data-loader";
import { buildPageMetadata } from "@/lib/metadata";

export const metadata: Metadata = buildPageMetadata({
  title: "right2solve — Executive Command Deck, Formal Verification & Passive Web/SRE Audit",
  description:
    "227,377 zero-Mathlib Lean 4.35.0 theorems across 6 independent kernels, 40 Tier-I papers, 34 Zenodo DOIs, interactive ORMEC dominance simulator, and 52 single-class Rule R7 forensic findings auditing lefttosolve.com.",
  path: "/",
  ogTitle: "right2solve — Executive Command Deck",
  ogDescription:
    "Entity-blind zero-Mathlib Lean 4.35.0 benchmark (227,377 theorems, 6 kernels), interactive ORMEC simplex dominance proof, and 52 Rule R7 findings.",
});

const FEATURED_FINDING_IDS = new Set(["MF-01", "MF-14", "MF-20", "CW-01", "CW-09", "CW-17"]);

export default function HomePage() {
  const scorecard = getScorecardData();
  const explorer = getExplorerData();
  const audit = getAuditData();

  const othernesSummary = scorecard.othernes_summary;
  const provedTheorems = Number(othernesSummary.proved_theorems ?? 227377);
  const tier1Papers = Number(othernesSummary.tier1_papers ?? 40);
  const totalDois = Number(othernesSummary.total_dois ?? 34);
  const totalSwhids = Number(othernesSummary.total_swhids ?? 57);
  const frozenPdfs = Number(othernesSummary.frozen_pdfs ?? 66);
  const independentKernels = Number(othernesSummary.independent_kernels ?? 6);
  const strictResolutions = Number(othernesSummary.confirmed_external_resolutions ?? 9);
  const top25ResearchSum = scorecard.top25_official_xray.reduce(
    (sum, r) => sum + r.confirmed_research,
    0,
  );

  const othernesScore = scorecard.scores.find((s) => s.entity_id === "othernes");
  const ltsTopScore = scorecard.scores.find((s) => s.entity_id === "marcusbuffett");

  const mathCount = audit.counts_by_domain.math_formal ?? 32;
  const cyberCount = audit.counts_by_domain.cyber_web ?? 20;

  const headlineKpis: readonly KpiItem[] = [
    {
      id: "proved-theorems",
      label: "Lean 4.35.0 Theorems",
      value: provedTheorems.toLocaleString("en-US"),
      detail: `7.7× LTS #1 · ${independentKernels} vs 1 Kernels · 94.1% 0-Mathlib`,
      tone: "crimson",
    },
    {
      id: "research-resolutions",
      label: "Research Resolutions",
      value: `${strictResolutions} vs ${top25ResearchSum}`,
      detail: "0thernes strict vs All-Top-25 LTS combined",
      tone: "emerald",
    },
    {
      id: "frozen-pdfs",
      label: "Frozen PDFs & Papers",
      value: `${frozenPdfs} / ${tier1Papers}`,
      detail: `${totalDois} DOIs · ${totalSwhids}/${totalSwhids} SWHIDs · LTS /papers: 0`,
      tone: "emerald",
    },
    {
      id: "standard-ormec",
      label: "Standard ORMEC",
      value: othernesScore ? (othernesScore.ormec1000 / 1000).toFixed(2) : "83.33",
      detail: `vs ${ltsTopScore ? (ltsTopScore.ormec1000 / 1000).toFixed(2) : "26.84"} LTS #1 · Proved ∀ wC ≤ 50%`,
      tone: "crimson",
    },
    {
      id: "r7-findings",
      label: "Rule R7 Findings",
      value: String(audit.total),
      detail: `${mathCount} Formal/Math · ${cyberCount} Passive Web/SRE`,
      tone: "crimson",
    },
    {
      id: "grand-problems",
      label: "Grand Problems Retired",
      value: scorecard.meta.grand_problems_retired,
      detail: "Explicit Honest Parity · Not Peer Reviewed",
      tone: "amber",
    },
  ];

  const featuredExcerpts = audit.findings.filter((f) => FEATURED_FINDING_IDS.has(f.id));

  const routeCards = [
    {
      href: "/scorecard",
      title: "Scorecard & 1,237-Solver X-Ray",
      tag: "32 BENCHMARKS · ORMEC",
      desc: "Interactive 4-weight simulator, 954k→122k point waterfall, 9-day velocity collapse, Top-25 X-ray, and searchable 1,237-solver table.",
      icon: Scale,
    },
    {
      href: "/audit",
      title: "Dual 10-Class Rule R7 War Room",
      tag: `${audit.total} UNIQUE DEFECTS`,
      desc: `${mathCount} Formal/Math/Governance + ${cyberCount} Passive Cyber/SRE findings, strictly single-class with public anchors and mechanical defenses.`,
      icon: ShieldAlert,
    },
    {
      href: "/explorer",
      title: "0thernes Sovereign Corpus",
      tag: `${tier1Papers} TIER-I · 17 BUILDS`,
      desc: `${totalSwhids}/${totalSwhids} SWHIDs, ${totalDois} DOIs, 120-result A–F ledger, 9 external resolutions, Mazzotta 198 vs 202 erratum, and 4 LTS Lean bridges.`,
      icon: Compass,
    },
    {
      href: "/forensics",
      title: "Passive Cyber, SRE & Web Forensics",
      tag: "GRADE A+ DIFF",
      desc: "3-origin security header matrix, live /api/web-forensics re-check, 11-route latency/payload audit, and explicit credit where LTS excels.",
      icon: ShieldCheck,
    },
    {
      href: "/paper",
      title: "AMS-LaTeX White Paper Hub",
      tag: "MONOGRAPH · CITATIONS",
      desc: "Self-hosted KaTeX formal equations, Schema.org ScholarlyArticle metadata, BibTeX/CFF copy box, CRediT roles, and AI disclosure.",
      icon: FileText,
    },
    {
      href: "/verify",
      title: "Lean 4.35.0 & SHA-256 Vault",
      tag: "48/48 AXIOMS · 0 CHOICE",
      desc: "Verbatim #print axioms receipt, 6-kernel replay & Palomar comparator.json targets, SHA-256 dataset digests, and clean-clone commands.",
      icon: Cpu,
    },
  ] as const;

  return (
    <main id="main" className="mx-auto max-w-7xl space-y-8 px-4 py-7 sm:px-6 sm:py-10">
      {/* 1. Dual-Voice Executive Hero */}
      <VoicePageHeader
        section="hero"
        variant="crimson"
        useHeroActions
        metaPills={[
          { label: "Baseline", value: "2026-12-05 UTC", tone: "steel" },
          { label: "Theorems", value: provedTheorems.toLocaleString("en-US"), tone: "crimson" },
          { label: "Kernels", value: `${independentKernels} vs 1`, tone: "emerald" },
          { label: "Tier-I Papers", value: String(tier1Papers), tone: "emerald" },
          { label: "Rule R7", value: `${audit.total} Unique`, tone: "crimson" },
          { label: "Grand Problems", value: scorecard.meta.grand_problems_retired, tone: "amber" },
        ]}
      />

      {/* 2. Unified Headline KPI Strip */}
      <KpiStrip items={headlineKpis} />

      {/* 3. Interactive 3D / 2D Crimson Verification Lattice */}
      <SectionFrame
        eyebrow="INTERACTIVE 6-KERNEL VERIFICATION LATTICE"
        title="0thernes 6-Kernel Fortress vs lefttosolve.com 954,140-Point Cloud"
        subtitle="Click any of the 40 Tier-I paper nodes to inspect its commit-pinned repository, theorem count, SWHID, and Zenodo DOI — or switch camera presets and toggle 2D SVG / 3D WebGL."
        badge="40 TIER-I NODES · 6 KERNELS"
      >
        <VerificationLatticeCanvas papers={explorer.papers} />
      </SectionFrame>

      {/* 4. Quick Interactive ORMEC Simulator + Dominance Certificate */}
      <SectionFrame
        eyebrow="ENTITY-BLIND PURE-INTEGER RUBRIC"
        title="Quick ORMEC Simplex Dominance Simulator"
        subtitle="Adjust all four integer weights live. Lean 4.35.0 proves strict 0thernes dominance over all 154,751 weight vectors with wC <= 50%, while honestly surrendering #1 to jleguina at wC = 100%."
        badge="154,751 VECTORS PROVED"
        actions={
          <Link
            href="/scorecard"
            className="inline-flex items-center gap-1.5 rounded border border-[#ff4d6d]/60 bg-[#7f0019]/40 px-3.5 py-2 font-mono text-xs font-semibold text-[#f5f2f0] transition-colors hover:bg-[#dc143c]"
          >
            <span>Open Full Scorecard &amp; 1,237 Solvers</span>
            <ArrowRight className="h-3.5 w-3.5" aria-hidden="true" />
          </Link>
        }
      >
        <div className="space-y-5">
          <OrmecSimulator entities={scorecard.entities} />
          <div className="grid gap-4 lg:grid-cols-2">
            <KaTeXFormula id="dominance_theorem" />
            <KaTeXFormula id="honest_crossover" />
          </div>
        </div>
      </SectionFrame>

      {/* 5. Top Rule R7 War Room Excerpts */}
      <WarRoomExcerpts
        excerpts={featuredExcerpts}
        totalCount={audit.total}
        mathCount={mathCount}
        cyberCount={cyberCount}
      />

      {/* 6. Platform Surface Directory */}
      <SectionFrame
        eyebrow="COMPLETE AUDIT ARCHITECTURE"
        title="Explore Every Verification Surface"
        subtitle="All 7 application routes run strictly read-only against SHA-256-locked datasets, zero databases, zero cookies, and Grade A+ security headers."
        variant="subtle"
      >
        <div className="grid gap-4 sm:grid-cols-2 lg:grid-cols-3">
          {routeCards.map((card) => {
            const Icon = card.icon;
            return (
              <Link
                key={card.href}
                href={card.href}
                className="group flex flex-col justify-between rounded-md border border-[#94a3b8]/20 bg-[#050507]/85 p-4 transition-colors hover:border-[#ff4d6d]/60 hover:bg-[#12121a]"
              >
                <div>
                  <div className="flex items-center justify-between gap-2">
                    <span className="flex h-8 w-8 items-center justify-center rounded border border-[#ff4d6d]/40 bg-[#7f0019]/30 text-[#ff4d6d]">
                      <Icon className="h-4 w-4" aria-hidden="true" />
                    </span>
                    <span className="font-mono text-[10px] font-semibold tracking-wider text-[#ff4d6d]">
                      {card.tag}
                    </span>
                  </div>
                  <h3 className="font-display mt-3 text-base font-bold text-[#f5f2f0] group-hover:text-[#ff4d6d]">
                    {card.title}
                  </h3>
                  <p className="mt-1.5 text-xs leading-relaxed text-[#94a3b8]">
                    {card.desc}
                  </p>
                </div>

                <span className="mt-4 inline-flex items-center gap-1 font-mono text-[11px] font-semibold text-[#cbd5e1] group-hover:text-[#f5f2f0]">
                  <BookOpen className="h-3 w-3 text-[#ff4d6d]" aria-hidden="true" />
                  <span>Open {card.href}</span>
                  <ArrowRight className="h-3 w-3 transition-transform group-hover:translate-x-0.5" aria-hidden="true" />
                </span>
              </Link>
            );
          })}
        </div>
      </SectionFrame>

      {/* 7. Honest Epistemic Ledger Banner (Always Visible & Byte-Identical Across Modes) */}
      <HonestBoundaryBanner defaultExpanded />
    </main>
  );
}
