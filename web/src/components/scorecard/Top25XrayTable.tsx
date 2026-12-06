// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import { ChevronDown, ChevronUp, History, ShieldAlert, Sparkles } from "lucide-react";
import { useMemo, useState } from "react";
import type { ScorecardDataset } from "@/lib/schemas";

export type Top25Row = ScorecardDataset["top25_official_xray"][number];

export interface HistoricalDec4Note {
  readonly dec4_public_only_theorems: number;
  readonly dec5_unified_public_theorems: number;
  readonly prior_public_plus_local: number;
  readonly prior_public_only: number;
  readonly note: string;
}

export interface Top25XrayTableProps {
  readonly rows: readonly Top25Row[];
  readonly historicalNote: HistoricalDec4Note;
  readonly othernesStrictResearch: number;
}

export function Top25XrayTable({
  rows,
  historicalNote,
  othernesStrictResearch,
}: Top25XrayTableProps) {
  const [showAll25, setShowAll25] = useState(false);
  const [historyOpen, setHistoryOpen] = useState(false);

  const aggregates = useMemo(() => {
    let totalPts = 0;
    let totalPrs = 0;
    let totalPending = 0;
    let totalSteps = 0;
    let totalResearch = 0;
    let totalFlagged = 0;
    let totalReviewed = 0;

    for (const r of rows) {
      totalPts += r.official_points;
      totalPrs += r.total_prs;
      totalPending += r.pending;
      totalSteps += r.steps;
      totalResearch += r.confirmed_research;
      totalFlagged += r.flagged_bogus;
      totalReviewed += r.reviewed_total;
    }

    const avgFlagPct =
      totalReviewed > 0 ? ((totalFlagged / totalReviewed) * 100).toFixed(1) : "0.0";

    return {
      totalPts,
      totalPrs,
      totalPending,
      totalSteps,
      totalResearch,
      totalFlagged,
      totalReviewed,
      avgFlagPct,
    };
  }, [rows]);

  const visibleRows = showAll25 ? rows : rows.slice(0, 10);

  return (
    <div className="space-y-5">
      {/* Top-25 Aggregate Telemetry Strip */}
      <div className="grid grid-cols-2 gap-3 lg:grid-cols-4">
        <div className="rounded-md border border-[#ff4d6d]/35 bg-[#0b0b10] p-3.5">
          <p className="font-mono text-[10px] font-semibold uppercase tracking-[0.12em] text-[#94a3b8]">
            All-Top-25 Research Solves
          </p>
          <p className="font-mono-tabular mt-1 text-xl font-bold text-[#ff4d6d]">
            {aggregates.totalResearch} total
          </p>
          <p className="mt-0.5 text-[11px] text-[#cbd5e1]">
            0thernes solo: <strong className="text-[#34d399]">{othernesStrictResearch} strict</strong>
          </p>
        </div>

        <div className="rounded-md border border-[#f59e0b]/35 bg-[#0b0b10] p-3.5">
          <p className="font-mono text-[10px] font-semibold uppercase tracking-[0.12em] text-[#94a3b8]">
            Top-25 Flagged Rate
          </p>
          <p className="font-mono-tabular mt-1 text-xl font-bold text-[#fbbf24]">
            {aggregates.avgFlagPct}%
          </p>
          <p className="mt-0.5 text-[11px] text-[#cbd5e1]">
            {aggregates.totalFlagged.toLocaleString("en-US")} /{" "}
            {aggregates.totalReviewed.toLocaleString("en-US")} reviewed
          </p>
        </div>

        <div className="rounded-md border border-[#94a3b8]/25 bg-[#0b0b10] p-3.5">
          <p className="font-mono text-[10px] font-semibold uppercase tracking-[0.12em] text-[#94a3b8]">
            Top-25 Pending Backlog
          </p>
          <p className="font-mono-tabular mt-1 text-xl font-bold text-[#f5f2f0]">
            {aggregates.totalPending.toLocaleString("en-US")}
          </p>
          <p className="mt-0.5 text-[11px] text-[#94a3b8]">
            Unreviewed PRs holding official points
          </p>
        </div>

        <div className="rounded-md border border-[#94a3b8]/25 bg-[#0b0b10] p-3.5">
          <p className="font-mono text-[10px] font-semibold uppercase tracking-[0.12em] text-[#94a3b8]">
            Top-25 Partial Step Leaves
          </p>
          <p className="font-mono-tabular mt-1 text-xl font-bold text-[#f5f2f0]">
            {aggregates.totalSteps.toLocaleString("en-US")}
          </p>
          <p className="mt-0.5 text-[11px] text-[#94a3b8]">
            Of {aggregates.totalPrs.toLocaleString("en-US")} merged Top-25 PRs
          </p>
        </div>
      </div>

      {/* Responsive Desktop Table */}
      <div className="hidden overflow-x-auto rounded-lg border border-[#94a3b8]/20 bg-[#0b0b10] md:block">
        <table className="w-full min-w-[820px] border-collapse text-left">
          <thead>
            <tr className="border-b border-[#94a3b8]/20 bg-[#12121a] font-mono text-[10px] uppercase tracking-[0.12em] text-[#94a3b8]">
              <th className="px-3 py-2.5">#</th>
              <th className="px-3 py-2.5">LTS Handle</th>
              <th className="px-3 py-2.5 text-right">Official Pts</th>
              <th className="px-3 py-2.5 text-right">PRs</th>
              <th className="px-3 py-2.5 text-right">Pending</th>
              <th className="px-3 py-2.5 text-right">Steps</th>
              <th className="px-3 py-2.5 text-right">OEIS</th>
              <th className="px-3 py-2.5 text-right">Research</th>
              <th className="px-3 py-2.5 text-right">Flagged %</th>
              <th className="px-3 py-2.5 text-right">Wiki Lemmas</th>
              <th className="px-3 py-2.5">Declared Model</th>
            </tr>
          </thead>
          <tbody className="divide-y divide-[#94a3b8]/12 font-mono text-xs">
            {visibleRows.map((row) => {
              const flagPct = (row.flagged_rate_bps / 100).toFixed(1);
              const highFlag = row.flagged_rate_bps >= 3000;
              const zeroConfirmed =
                row.confirmed_oeis === 0 &&
                row.confirmed_non_oeis === 0 &&
                row.confirmed_research === 0;
              return (
                <tr
                  key={row.handle}
                  className="transition-colors hover:bg-[#12121a]/80"
                >
                  <td className="font-mono-tabular px-3 py-2 text-[#94a3b8]">
                    {row.rank}
                  </td>
                  <td className="px-3 py-2 font-semibold text-[#f5f2f0]">
                    <div className="flex items-center gap-1.5">
                      <span>{row.handle}</span>
                      {zeroConfirmed ? (
                        <span
                          title="0 confirmed solves in baseline"
                          className="rounded border border-[#ff1e38]/50 bg-[#7f0019]/35 px-1.5 py-0.5 text-[9px] text-[#ff4d6d]"
                        >
                          0 CONFIRMED
                        </span>
                      ) : null}
                      {row.rank === 3 ? (
                        <span className="rounded border border-[#10b981]/40 bg-[#10b981]/12 px-1.5 py-0.5 text-[9px] text-[#34d399]">
                          0.5% FLAG
                        </span>
                      ) : null}
                    </div>
                  </td>
                  <td className="font-mono-tabular px-3 py-2 text-right font-semibold text-[#f5f2f0]">
                    {row.official_points.toLocaleString("en-US")}
                  </td>
                  <td className="font-mono-tabular px-3 py-2 text-right text-[#cbd5e1]">
                    {row.total_prs.toLocaleString("en-US")}
                  </td>
                  <td className="font-mono-tabular px-3 py-2 text-right text-[#fbbf24]">
                    {row.pending.toLocaleString("en-US")}
                  </td>
                  <td className="font-mono-tabular px-3 py-2 text-right text-[#94a3b8]">
                    {row.steps.toLocaleString("en-US")}
                  </td>
                  <td className="font-mono-tabular px-3 py-2 text-right text-[#cbd5e1]">
                    {row.confirmed_oeis.toLocaleString("en-US")}
                  </td>
                  <td className="font-mono-tabular px-3 py-2 text-right font-semibold text-[#34d399]">
                    {row.confirmed_research}
                  </td>
                  <td
                    className={`font-mono-tabular px-3 py-2 text-right font-semibold ${
                      highFlag
                        ? "text-[#ff4d6d]"
                        : row.flagged_rate_bps <= 500
                          ? "text-[#34d399]"
                          : "text-[#fbbf24]"
                    }`}
                  >
                    {flagPct}%
                  </td>
                  <td className="font-mono-tabular px-3 py-2 text-right text-[#cbd5e1]">
                    {row.wiki_lemmas.toLocaleString("en-US")}
                  </td>
                  <td className="max-w-[165px] truncate px-3 py-2 text-[11px] text-[#94a3b8]">
                    {row.primary_model}
                  </td>
                </tr>
              );
            })}
          </tbody>
        </table>
      </div>

      {/* Mobile Cards (< md) — Zero horizontal overflow at 375px */}
      <div className="grid gap-3 md:hidden">
        {visibleRows.map((row) => {
          const flagPct = (row.flagged_rate_bps / 100).toFixed(1);
          return (
            <div
              key={row.handle}
              className="rounded-md border border-[#94a3b8]/20 bg-[#0b0b10] p-3.5 font-mono text-xs"
            >
              <div className="flex items-center justify-between gap-2">
                <span className="font-bold text-[#f5f2f0]">
                  #{row.rank} {row.handle}
                </span>
                <span className="font-mono-tabular font-bold text-[#ff4d6d]">
                  {row.official_points.toLocaleString("en-US")} pts
                </span>
              </div>
              <div className="mt-2 grid grid-cols-3 gap-2 text-[11px]">
                <div>
                  <span className="block text-[#94a3b8]">PRs / Steps</span>
                  <span className="font-mono-tabular text-[#f5f2f0]">
                    {row.total_prs} / {row.steps}
                  </span>
                </div>
                <div>
                  <span className="block text-[#94a3b8]">Research / OEIS</span>
                  <span className="font-mono-tabular text-[#34d399]">
                    {row.confirmed_research} / {row.confirmed_oeis}
                  </span>
                </div>
                <div>
                  <span className="block text-[#94a3b8]">Flagged %</span>
                  <span
                    className={`font-mono-tabular font-semibold ${
                      row.flagged_rate_bps >= 3000 ? "text-[#ff4d6d]" : "text-[#fbbf24]"
                    }`}
                  >
                    {flagPct}%
                  </span>
                </div>
              </div>
              <p className="mt-1.5 truncate text-[10px] text-[#94a3b8]">
                Pending: {row.pending} · Wiki lemmas: {row.wiki_lemmas.toLocaleString("en-US")} ·{" "}
                {row.primary_model}
              </p>
            </div>
          );
        })}
      </div>

      {/* Toggle 10 / All 25 */}
      <div className="flex flex-wrap items-center justify-between gap-3">
        <button
          type="button"
          onClick={() => setShowAll25((prev) => !prev)}
          className="inline-flex items-center gap-1.5 rounded border border-[#94a3b8]/30 bg-[#12121a] px-3.5 py-2 font-mono text-xs font-semibold text-[#f5f2f0] transition-colors hover:border-[#ff4d6d]/60"
        >
          <span>{showAll25 ? "Collapse to Top 10" : `Show All ${rows.length} Official Leaders`}</span>
          {showAll25 ? (
            <ChevronUp className="h-3.5 w-3.5" aria-hidden="true" />
          ) : (
            <ChevronDown className="h-3.5 w-3.5" aria-hidden="true" />
          )}
        </button>

        <p className="flex items-center gap-1.5 font-mono text-[11px] text-[#94a3b8]">
          <Sparkles className="h-3.5 w-3.5 text-[#34d399]" aria-hidden="true" />
          <span>
            Clean high-signal researchers outside Top-25 points: <strong className="text-[#f5f2f0]">tatashbar</strong> (4 research, 0% flag) &amp;{" "}
            <strong className="text-[#f5f2f0]">coracle-us</strong> (4 research, 0% flag).
          </span>
        </p>
      </div>

      {/* Dated Dec 4 -> Dec 5 Historical Continuity Drawer */}
      <div className="rounded-lg border border-[#94a3b8]/25 bg-[#0b0b10]">
        <button
          type="button"
          onClick={() => setHistoryOpen((prev) => !prev)}
          aria-expanded={historyOpen}
          className="flex w-full items-center justify-between gap-3 px-4 py-3 text-left transition-colors hover:bg-[#12121a]"
        >
          <div className="flex items-center gap-2.5">
            <History className="h-4 w-4 shrink-0 text-[#fbbf24]" aria-hidden="true" />
            <span className="font-mono text-xs font-semibold text-[#f5f2f0]">
              Historical Continuity Drawer: Dec 4 → Dec 5 Release Surge &amp; Prior Script Audit
            </span>
          </div>
          {historyOpen ? (
            <ChevronUp className="h-4 w-4 shrink-0 text-[#94a3b8]" aria-hidden="true" />
          ) : (
            <ChevronDown className="h-4 w-4 shrink-0 text-[#94a3b8]" aria-hidden="true" />
          )}
        </button>

        {historyOpen ? (
          <div className="space-y-3 border-t border-[#94a3b8]/15 px-4 py-4 text-xs leading-relaxed text-[#cbd5e1]">
            <p className="flex items-start gap-2 text-[#fbbf24]">
              <ShieldAlert className="mt-0.5 h-4 w-4 shrink-0" aria-hidden="true" />
              <span>{historicalNote.note}</span>
            </p>
            <div className="grid gap-3 sm:grid-cols-3">
              <div className="rounded border border-[#94a3b8]/20 bg-[#12121a] p-3 font-mono">
                <span className="block text-[10px] uppercase text-[#94a3b8]">
                  Dec 4 Public-Only Theorems
                </span>
                <span className="font-mono-tabular mt-1 block text-base font-bold text-[#cbd5e1]">
                  {historicalNote.dec4_public_only_theorems.toLocaleString("en-US")}
                </span>
              </div>
              <div className="rounded border border-[#ff4d6d]/35 bg-[#12121a] p-3 font-mono">
                <span className="block text-[10px] uppercase text-[#ff4d6d]">
                  Dec 5 Unified Public Theorems
                </span>
                <span className="font-mono-tabular mt-1 block text-base font-bold text-[#f5f2f0]">
                  {historicalNote.dec5_unified_public_theorems.toLocaleString("en-US")}
                </span>
              </div>
              <div className="rounded border border-[#94a3b8]/20 bg-[#12121a] p-3 font-mono">
                <span className="block text-[10px] uppercase text-[#94a3b8]">
                  Prior Dec 4 Two-Row Script
                </span>
                <span className="font-mono-tabular mt-1 block text-sm font-bold text-[#cbd5e1]">
                  {historicalNote.prior_public_plus_local} (pub+loc) /{" "}
                  {historicalNote.prior_public_only} (pub)
                </span>
              </div>
            </div>
          </div>
        ) : null}
      </div>
    </div>
  );
}
