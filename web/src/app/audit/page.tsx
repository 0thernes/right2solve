// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import type { Metadata } from "next";
import { RuleR7WarRoom } from "@/components/audit/RuleR7WarRoom";
import { HonestBoundaryBanner } from "@/components/hud/HonestBoundaryBanner";
import { SectionFrame } from "@/components/hud/SectionFrame";
import { VoicePageHeader } from "@/components/hud/VoicePageHeader";
import { getAuditData, getScorecardData } from "@/lib/data-loader";
import { buildPageMetadata } from "@/lib/metadata";
import { R7_CLASSES } from "@/lib/schemas";

export const metadata: Metadata = buildPageMetadata({
  title: "Dual 10-Class Rule R7 Forensic War Room",
  description:
    "52 strictly unique single-class Build Standard Rule R7 findings auditing lefttosolve.com: 32 Mathematical/Formal/Governance defects and 20 passive Cyber/SRE/Web defects, each paired with public evidence anchors and right2solve mechanical defenses.",
  path: "/audit",
  ogTitle: "Dual 10-Class Rule R7 Forensic War Room | right2solve",
  ogDescription:
    "52 single-class Rule R7 findings (32 Formal/Math + 20 Passive Web/SRE) with searchable evidence drawers and implemented mechanical defenses.",
});

export default function AuditPage() {
  const audit = getAuditData();
  const scorecard = getScorecardData();

  const mathCount = audit.counts_by_domain.math_formal ?? 32;
  const cyberCount = audit.counts_by_domain.cyber_web ?? 20;
  const provedTheorems = Number(scorecard.othernes_summary.proved_theorems ?? 227377);
  const tier1Papers = Number(scorecard.othernes_summary.tier1_papers ?? 40);

  return (
    <main id="main" className="mx-auto max-w-7xl space-y-8 px-4 py-7 sm:px-6 sm:py-10">
      <VoicePageHeader
        section="warRoom"
        variant="crimson"
        metaPills={[
          { label: "Total Findings", value: String(audit.total), tone: "crimson" },
          { label: "Math & Formal", value: String(mathCount), tone: "crimson" },
          { label: "Cyber, SRE & Web", value: String(cyberCount), tone: "emerald" },
          { label: "0thernes Theorems", value: provedTheorems.toLocaleString("en-US"), tone: "steel" },
          { label: "Tier-I Papers", value: String(tier1Papers), tone: "steel" },
          { label: "Grand Problems", value: scorecard.meta.grand_problems_retired, tone: "amber" },
        ]}
      />

      {/* 10-Class Single-Exclusivity Summary Strip */}
      <SectionFrame
        eyebrow="BUILD STANDARD RULE R7 DISTRIBUTION"
        title="10 Strictly Mutually Exclusive Finding Classes (Sum = 52)"
        subtitle="Every defect across both mathematical verification and web infrastructure is assigned exactly one Rule R7 class — zero double-counting, zero vague labels."
        variant="subtle"
      >
        <div className="grid grid-cols-2 gap-2.5 sm:grid-cols-5 lg:grid-cols-10">
          {R7_CLASSES.map((cls) => (
            <div
              key={cls}
              className="rounded-md border border-[#94a3b8]/20 bg-[#050507] px-3 py-2.5 text-center font-mono"
            >
              <span className="block text-[10px] font-semibold uppercase tracking-wider text-[#ff4d6d]">
                {cls}
              </span>
              <span className="font-mono-tabular mt-1 block text-xl font-bold text-[#f5f2f0]">
                {audit.counts_by_class[cls] ?? 0}
              </span>
            </div>
          ))}
        </div>
      </SectionFrame>

      {/* Interactive 52-Finding War Room */}
      <SectionFrame
        eyebrow="INTERACTIVE EVIDENCE MATRIX"
        title="Searchable 52-Finding Audit Ledger"
        subtitle="Filter by domain (Math/Formal vs Cyber/SRE/Web), Rule R7 class, severity, or keyword. Expand any card to inspect the public anchor and mechanical counter-defense."
        badge="10 / 10 CLASSES"
      >
        <RuleR7WarRoom findings={audit.findings} />
      </SectionFrame>

      {/* Byte-Identical Epistemic Honesty Banner */}
      <HonestBoundaryBanner defaultExpanded />
    </main>
  );
}
