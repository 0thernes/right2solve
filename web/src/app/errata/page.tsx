// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import type { Metadata } from "next";
import { ErrataLedgerClient } from "@/components/errata/ErrataLedgerClient";
import { HonestBoundaryBanner } from "@/components/hud/HonestBoundaryBanner";
import { SectionFrame } from "@/components/hud/SectionFrame";
import { VoicePageHeader } from "@/components/hud/VoicePageHeader";
import { getLtsErrataData, getScorecardData } from "@/lib/data-loader";
import { buildPageMetadata } from "@/lib/metadata";

export const metadata: Metadata = buildPageMetadata({
  title: "Live LTS Disproof & Non-PR Errata Ledger (@0thernes)",
  description:
    "43 live zero-PR GitHub Issues filed by @0thernes on lefttosolve2/open-math-agents (34 formal Review reports + 9 checker/wiki/governance errata) backed by 16 SHA-256-frozen 6-kernel monographs.",
  path: "/errata",
  ogTitle: "Live LTS Disproof & Non-PR Errata Ledger (@0thernes) | right2solve",
  ogDescription:
    "Interactive receipt ledger of 43 live @0thernes non-PR Review & Infra Issues on lefttosolve2/open-math-agents plus 16 frozen 6-kernel Lean 4.35.0 monographs.",
});

export default function ErrataPage() {
  const errata = getLtsErrataData();
  const scorecard = getScorecardData();

  return (
    <main id="main" className="mx-auto max-w-7xl space-y-8 px-4 py-7 sm:px-6 sm:py-10">
      <VoicePageHeader
        section="errata"
        variant="crimson"
        metaPills={[
          {
            label: "Live OMA Issues",
            value: String(errata.summary.total_issues),
            tone: "crimson",
          },
          {
            label: "Review Reports",
            value: String(errata.summary.review_reports),
            tone: "crimson",
          },
          {
            label: "Infra & Wiki Bugs",
            value: String(errata.summary.infra_reports),
            tone: "emerald",
          },
          {
            label: "PRs Submitted",
            value: String(errata.summary.pull_requests_submitted),
            tone: "emerald",
          },
          {
            label: "Frozen PDFs",
            value: String(errata.summary.frozen_monographs),
            tone: "steel",
          },
          {
            label: "Grand Problems",
            value: scorecard.meta.grand_problems_retired,
            tone: "amber",
          },
        ]}
      />

      <SectionFrame
        eyebrow="SHA-256-PINNED LIVE DISPATCH RECEIPTS"
        title="Interactive @0thernes Non-PR Audit & Errata Dispatch Ledger"
        subtitle="Every GitHub issue below was live-verified against lefttosolve2/open-math-agents and validated against tools/review_vote.py before submission."
        badge="ZERO PRs · 43 LIVE"
      >
        <ErrataLedgerClient
          issues={errata.issues}
          monographs={errata.monographs}
          countsByCategory={errata.summary.counts_by_category}
          auditorProfileUrl={errata.auditor_profile_url}
          githubIssuesUrl={errata.github_issues_url}
        />
      </SectionFrame>

      <HonestBoundaryBanner defaultExpanded />
    </main>
  );
}
