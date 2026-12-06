// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import type { Metadata } from "next";
import {
  CorpusExplorerClient,
  type ExternalResolutionItem,
  type PalomarInProgress,
  type PalomarLiveEntry,
} from "@/components/explorer/CorpusExplorerClient";
import { HonestBoundaryBanner } from "@/components/hud/HonestBoundaryBanner";
import { VoicePageHeader } from "@/components/hud/VoicePageHeader";
import { KaTeXFormula } from "@/components/math/KaTeXFormula";
import { getExplorerData, getScorecardData } from "@/lib/data-loader";

export const metadata: Metadata = {
  title: "0thernes Sovereign Corpus Explorer",
  description:
    "Filterable registry of 40 Tier-I research papers and 17 Tier-II builds (57/57 SWHIDs, 34 live Zenodo DOIs), 120-result A–F ledger distribution, 9 external resolutions including Mazzotta 198 vs 202 erratum, 4 sovereign LTS Lean 4.35.0 bridges, and Palomar v0.4 status.",
  alternates: {
    canonical: "/explorer",
  },
  openGraph: {
    title: "0thernes Sovereign Corpus Explorer | right2solve",
    description:
      "40 Tier-I papers, 17 audited builds, 57/57 SWHIDs, 34 Zenodo DOIs, 15 live Palomar v0.4 entries, and 4 sovereign LTS Lean bridges.",
    url: "/explorer",
  },
};

function parseLedgerByKind(raw: unknown): Record<string, number> {
  const fallback: Record<string, number> = { A: 4, B: 31, C: 16, D: 0, E: 55, F: 14 };
  if (!raw || typeof raw !== "object") return fallback;
  const out: Record<string, number> = {};
  for (const [k, v] of Object.entries(raw as Record<string, unknown>)) {
    if (typeof v === "number") out[k] = v;
  }
  return Object.keys(out).length > 0 ? out : fallback;
}

function parseExternalResolutions(raw: unknown): ExternalResolutionItem[] {
  if (!Array.isArray(raw)) return [];
  return raw
    .filter((x): x is Record<string, unknown> => Boolean(x && typeof x === "object"))
    .map((x) => ({
      id: typeof x.id === "string" ? x.id : "",
      archive_id: typeof x.archive_id === "string" ? x.archive_id : "",
      target: typeof x.target === "string" ? x.target : "",
      result: typeof x.result === "string" ? x.result : "",
      doi: typeof x.doi === "string" ? x.doi : null,
    }))
    .filter((x) => x.id.length > 0);
}

function parsePalomarLive(raw: unknown): PalomarLiveEntry[] {
  if (!Array.isArray(raw)) return [];
  return raw
    .filter((x): x is Record<string, unknown> => Boolean(x && typeof x === "object"))
    .map((x) => ({
      archive_id: typeof x.archive_id === "string" ? x.archive_id : "",
      slug: typeof x.slug === "string" ? x.slug : "",
      palomar_id: typeof x.palomar_id === "string" ? x.palomar_id : "",
      palomar_url: typeof x.palomar_url === "string" ? x.palomar_url : "",
      doi: typeof x.doi === "string" ? x.doi : null,
    }))
    .filter((x) => x.palomar_id.length > 0);
}

function parsePalomarInProgress(raw: unknown): PalomarInProgress {
  if (!raw || typeof raw !== "object") {
    return { submitted: [], wave5_remediations: [] };
  }
  const rec = raw as Record<string, unknown>;
  const submitted = Array.isArray(rec.submitted)
    ? rec.submitted
        .filter((x): x is Record<string, unknown> => Boolean(x && typeof x === "object"))
        .map((x) => ({
          slug: typeof x.slug === "string" ? x.slug : "",
          palomar_id: typeof x.palomar_id === "string" ? x.palomar_id : "",
          status: typeof x.status === "string" ? x.status : "",
        }))
        .filter((x) => x.palomar_id.length > 0)
    : [];
  const wave5 = Array.isArray(rec.wave5_remediations)
    ? rec.wave5_remediations.filter((x): x is string => typeof x === "string")
    : [];
  return { submitted, wave5_remediations: wave5 };
}

export default function ExplorerPage() {
  const explorer = getExplorerData();
  const scorecard = getScorecardData();

  const summary = explorer.summary;
  const tier1Count = typeof summary.tier1_count === "number" ? summary.tier1_count : 40;
  const tier2Count = typeof summary.tier2_count === "number" ? summary.tier2_count : 17;
  const totalDois = typeof summary.total_dois === "number" ? summary.total_dois : 34;
  const totalSwhids = typeof summary.total_swhids === "number" ? summary.total_swhids : 57;
  const ledgerTotal = typeof summary.ledger_total === "number" ? summary.ledger_total : 120;
  const ledgerByKind = parseLedgerByKind(summary.ledger_by_kind);
  const externalResolutions = parseExternalResolutions(summary.external_resolutions_9);
  const palomarLiveEntries = parsePalomarLive(summary.palomar_live_entries);
  const palomarInProgress = parsePalomarInProgress(summary.palomar_in_progress);

  return (
    <main id="main" className="mx-auto max-w-7xl space-y-8 px-4 py-7 sm:px-6 sm:py-10">
      <VoicePageHeader
        section="explorer"
        variant="crimson"
        metaPills={[
          { label: "Tier-I Papers", value: String(tier1Count), tone: "crimson" },
          { label: "Tier-II Builds", value: String(tier2Count), tone: "steel" },
          { label: "Zenodo DOIs", value: String(totalDois), tone: "emerald" },
          { label: "SWHIDs", value: `${totalSwhids} / ${totalSwhids}`, tone: "emerald" },
          { label: "Palomar Live", value: `${palomarLiveEntries.length} (v0.4)`, tone: "crimson" },
          { label: "Grand Problems", value: scorecard.meta.grand_problems_retired, tone: "amber" },
        ]}
      />

      {/* Signature External Resolution & Erratum Equations */}
      <div className="grid gap-4 lg:grid-cols-2">
        <KaTeXFormula id="banic_elezovic" />
        <KaTeXFormula id="mazzotta_erratum" />
      </div>

      {/* Full Interactive Corpus, Ledger, Resolutions, Bridges & Palomar */}
      <CorpusExplorerClient
        papers={explorer.papers}
        bridges={explorer.bridges}
        ledgerByKind={ledgerByKind}
        ledgerTotal={ledgerTotal}
        externalResolutions={externalResolutions}
        palomarLiveEntries={palomarLiveEntries}
        palomarInProgress={palomarInProgress}
      />

      <HonestBoundaryBanner compact />
    </main>
  );
}
