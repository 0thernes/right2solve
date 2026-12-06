// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import type { Metadata } from "next";
import { BenchmarksMatrix } from "@/components/charts/BenchmarksMatrix";
import {
  DailyVelocityChart,
  type DailyVelocityPoint,
} from "@/components/charts/DailyVelocityChart";
import { OrmecSimulator } from "@/components/charts/OrmecSimulator";
import { PointInflationWaterfall } from "@/components/charts/PointInflationWaterfall";
import { SolverScatterChart } from "@/components/charts/SolverScatterChart";
import { HonestBoundaryBanner } from "@/components/hud/HonestBoundaryBanner";
import { SectionFrame } from "@/components/hud/SectionFrame";
import { VoicePageHeader } from "@/components/hud/VoicePageHeader";
import { KaTeXFormula } from "@/components/math/KaTeXFormula";
import {
  Top25XrayTable,
  type HistoricalDec4Note,
} from "@/components/scorecard/Top25XrayTable";
import { getScorecardData, getSolversData } from "@/lib/data-loader";

export const metadata: Metadata = {
  title: "Head-to-Head Scorecard & 1,237-Solver X-Ray",
  description:
    "Interactive entity-blind ORMEC dominance simulator, 32-benchmark head-to-head matrix (27 wins, 2 parities, 3 honest losses), 954,140-point inflation waterfall, daily velocity collapse, Top-25 X-ray, and 1,237-solver explorer.",
  alternates: {
    canonical: "/scorecard",
  },
  openGraph: {
    title: "Head-to-Head Scorecard & 1,237-Solver X-Ray | right2solve",
    description:
      "Drag all four ORMEC weight sliders, inspect 32 benchmarks, decompose 954,140 LTS points, and explore all 1,237 solvers.",
    url: "/scorecard",
  },
};

function extractDailyVelocity(raw: unknown): readonly DailyVelocityPoint[] {
  if (!Array.isArray(raw)) return [];
  return raw
    .filter((item): item is Record<string, unknown> => Boolean(item && typeof item === "object"))
    .map((item) => ({
      date: typeof item.date === "string" ? item.date : "",
      count: typeof item.count === "number" ? item.count : 0,
    }))
    .filter((d) => d.date.length > 0);
}

function extractHistoricalNote(raw: Record<string, unknown>): HistoricalDec4Note {
  const priorRaw =
    raw.prior_dec4_two_row_script_ormec &&
    typeof raw.prior_dec4_two_row_script_ormec === "object"
      ? (raw.prior_dec4_two_row_script_ormec as Record<string, unknown>)
      : {};

  return {
    dec4_public_only_theorems:
      typeof raw.dec4_public_only_theorems === "number" ? raw.dec4_public_only_theorems : 16662,
    dec5_unified_public_theorems:
      typeof raw.dec5_unified_public_theorems === "number"
        ? raw.dec5_unified_public_theorems
        : 227377,
    prior_public_plus_local:
      typeof priorRaw.public_plus_local === "number" ? priorRaw.public_plus_local : 86.8,
    prior_public_only: typeof priorRaw.public_only === "number" ? priorRaw.public_only : 84.5,
    note:
      typeof raw.note === "string"
        ? raw.note
        : "Historical Dec 4 snapshot preserved for audit continuity only; live views use the unified Dec 5 entity-blind rubric.",
  };
}

export default function ScorecardPage() {
  const scorecard = getScorecardData();
  const solvers = getSolversData();

  const dailyVelocity = extractDailyVelocity(scorecard.lts_ledger.daily_velocity);
  const handedBackTotal =
    typeof scorecard.lts_ledger.handed_back_total === "number"
      ? scorecard.lts_ledger.handed_back_total
      : 380884;
  const totalProofs =
    typeof scorecard.lts_ledger.total_proofs === "number"
      ? scorecard.lts_ledger.total_proofs
      : 35558;
  const historicalNote = extractHistoricalNote(scorecard.historical_dec4_note);
  const othernesStrictResearch = Number(
    scorecard.othernes_summary.confirmed_external_resolutions ?? 9,
  );

  const wins = scorecard.benchmarks.filter((b) => b.outcome === "win").length;
  const parities = scorecard.benchmarks.filter((b) => b.outcome === "parity").length;
  const losses = scorecard.benchmarks.filter((b) => b.outcome === "honest_loss").length;

  const initialTablePage = {
    view: "table" as const,
    total: solvers.total,
    page: 1,
    limit: 25,
    rows: solvers.rows.slice(0, 25),
  };

  return (
    <main id="main" className="mx-auto max-w-7xl space-y-8 px-4 py-7 sm:px-6 sm:py-10">
      <VoicePageHeader
        section="scorecard"
        variant="crimson"
        metaPills={[
          { label: "Entities", value: String(scorecard.entities.length), tone: "steel" },
          {
            label: "32 Benchmarks",
            value: `${wins}W · ${parities}P · ${losses}L`,
            tone: "crimson",
          },
          { label: "LTS Solvers", value: solvers.total.toLocaleString("en-US"), tone: "steel" },
          { label: "Simplex Proved", value: "154,751 vectors", tone: "emerald" },
          { label: "Grand Problems", value: scorecard.meta.grand_problems_retired, tone: "amber" },
        ]}
      />

      {/* 1. Interactive ORMEC Dominance Simulator */}
      <SectionFrame
        id="ormec"
        eyebrow="INTERACTIVE SIMPLEX SENSITIVITY"
        title="Entity-Blind ORMEC Dominance Simulator"
        subtitle="Every sub-index (ASOI, FVTAI, RSEI, RCTI) is evaluated identically across all 15 entities in exact integer arithmetic matching Lean 4.35.0 Right2SolveScoring."
        badge="0 CLASSICAL.CHOICE"
      >
        <div className="space-y-5">
          <OrmecSimulator entities={scorecard.entities} />
          <div className="grid gap-4 lg:grid-cols-2">
            <KaTeXFormula id="ormec_integer" />
            <KaTeXFormula id="simplex_cardinality" />
          </div>
        </div>
      </SectionFrame>

      {/* 2. LTS Point Inflation Waterfall & Prefix Defect Rates */}
      <SectionFrame
        id="waterfall"
        eyebrow="SIGNAL-TO-NOISE LEDGER DECOMPOSITION"
        title="954,140 Official Points → 122,251 Confirmed Open (87.19% Noise)"
        subtitle="Exact accounting decomposition of the pinned Dec 5 lefttosolve.com /api/solved ledger and content/open_review.json prefix defect rates (94.5% arXiv non-novel/fail; 100.0% Wikipedia fail)."
        badge="LEAN CONSERVED"
      >
        <div className="space-y-4">
          <PointInflationWaterfall ltsLedger={scorecard.lts_ledger} />
          <KaTeXFormula id="noise_share" />
        </div>
      </SectionFrame>

      {/* 3. Daily Velocity Collapse & Graveyard Readout */}
      <SectionFrame
        id="velocity"
        eyebrow="9-DAY THROUGHPUT DECAY"
        title="Daily Proof Velocity Collapse & 380,884 Graveyard Attempts"
        subtitle="Merged PR intake peaked at 10,481/day on Nov 28 before dropping 91.5% to 894/day on Dec 3 while 380,884 agent attempts were handed back unproved."
      >
        <DailyVelocityChart
          dailyVelocity={dailyVelocity}
          handedBackTotal={handedBackTotal}
          totalProofs={totalProofs}
        />
      </SectionFrame>

      {/* 4. 32-Benchmark Head-to-Head Matrix */}
      <SectionFrame
        id="benchmarks"
        eyebrow="32 VERIFIABLE METRICS"
        title="Complete 32-Benchmark Comparative Matrix"
        subtitle="Filter across Formal Lean & TCB, Research Discovery, Scholarly Provenance, Polyglot & Empirics, and Honest Losses & Parity."
        badge={`${wins} WINS · ${parities} PARITY · ${losses} LOSSES`}
      >
        <BenchmarksMatrix benchmarks={scorecard.benchmarks} />
      </SectionFrame>

      {/* 5. Top-25 Official X-Ray + Dated Dec 4 -> Dec 5 Historical Drawer */}
      <SectionFrame
        id="top25"
        eyebrow="TOP-25 LEADERBOARD FORENSICS"
        title="Top-25 Official Leaderboard X-Ray & Historical Release Continuity"
        subtitle="Disaggregating official leaderboard points by pending backlog, partial step leaves, OEIS volume, research solves, and flagged defect rate."
        badge="25 NAMED LEADERS"
      >
        <Top25XrayTable
          rows={scorecard.top25_official_xray}
          historicalNote={historicalNote}
          othernesStrictResearch={othernesStrictResearch}
        />
      </SectionFrame>

      {/* 6. 1,237-Solver Signal Map & Paginated Explorer */}
      <SectionFrame
        id="solvers"
        eyebrow="FULL 1,237-SOLVER TELEMETRY"
        title="1,237-Solver Signal Map & Paginated API Explorer"
        subtitle="Interactive log-scale scatter backed by paginated GET /api/solvers (< 25 KB/page). Top-25 + Research Top-10 named verbatim; ranks #26–#1,237 anonymized as solver_#NNNN."
        badge="1,237 SOLVERS"
      >
        <SolverScatterChart
          initialScatterRows={solvers.rows}
          initialTablePage={initialTablePage}
        />
      </SectionFrame>

      <HonestBoundaryBanner defaultExpanded />
    </main>
  );
}
