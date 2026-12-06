// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import { Search } from "lucide-react";
import { useMemo, useState } from "react";
import { useVoice } from "@/components/hud/VoiceContext";
import type { ScorecardDataset } from "@/lib/schemas";

export type BenchmarkRow = ScorecardDataset["benchmarks"][number];

type BenchmarkCategory =
  | "ALL"
  | "Formal Lean & TCB"
  | "Research Discovery"
  | "Scholarly Provenance"
  | "Polyglot & Empirics"
  | "Honest Losses & Parity";

const CATEGORY_TABS: readonly BenchmarkCategory[] = [
  "ALL",
  "Formal Lean & TCB",
  "Research Discovery",
  "Scholarly Provenance",
  "Polyglot & Empirics",
  "Honest Losses & Parity",
];

function mapDomainToCategory(domain: string): Exclude<BenchmarkCategory, "ALL"> {
  switch (domain) {
    case "Formal Scale":
    case "SAT / Proofs":
    case "TCB Trust":
    case "Constructivity":
    case "Tamper Defense":
    case "Fidelity":
      return "Formal Lean & TCB";
    case "Discovery":
    case "Physics & OQP":
      return "Research Discovery";
    case "Publication":
    case "Provenance":
    case "Supply Chain":
    case "FAIR4RS":
      return "Scholarly Provenance";
    case "Polyglot":
    case "Falsifiability":
    case "Statistics":
    case "DevSecOps":
      return "Polyglot & Empirics";
    default:
      return "Honest Losses & Parity";
  }
}

export interface BenchmarksMatrixProps {
  readonly benchmarks: readonly BenchmarkRow[];
  readonly className?: string | undefined;
}

export function BenchmarksMatrix({ benchmarks, className = "" }: BenchmarksMatrixProps) {
  const { copy } = useVoice();
  const [category, setCategory] = useState<BenchmarkCategory>("ALL");
  const [outcomeFilter, setOutcomeFilter] = useState<"all" | "win" | "parity" | "honest_loss">(
    "all",
  );
  const [query, setQuery] = useState("");

  const countsByCategory = useMemo(() => {
    const counts: Record<BenchmarkCategory, number> = {
      ALL: benchmarks.length,
      "Formal Lean & TCB": 0,
      "Research Discovery": 0,
      "Scholarly Provenance": 0,
      "Polyglot & Empirics": 0,
      "Honest Losses & Parity": 0,
    };
    for (const row of benchmarks) {
      counts[mapDomainToCategory(row.domain)] += 1;
    }
    return counts;
  }, [benchmarks]);

  const countsByOutcome = useMemo(() => {
    const counts = { win: 0, parity: 0, honest_loss: 0 };
    for (const row of benchmarks) {
      counts[row.outcome] += 1;
    }
    return counts;
  }, [benchmarks]);

  const filtered = useMemo(() => {
    const q = query.trim().toLowerCase();
    return benchmarks.filter((row) => {
      if (category !== "ALL" && mapDomainToCategory(row.domain) !== category) {
        return false;
      }
      if (outcomeFilter !== "all" && row.outcome !== outcomeFilter) {
        return false;
      }
      if (q.length > 0) {
        const hay =
          `${row.id} ${row.domain} ${row.metric} ${row.othernes_public} ${row.othernes} ${row.lts_best} ${row.rank}`.toLowerCase();
        if (!hay.includes(q)) return false;
      }
      return true;
    });
  }, [benchmarks, category, outcomeFilter, query]);

  return (
    <div className={`space-y-4 ${className}`}>
      {/* Category Pills */}
      <div className="flex flex-wrap items-center gap-1.5" role="group" aria-label="Benchmark category filters">
        {CATEGORY_TABS.map((tab) => {
          const active = category === tab;
          return (
            <button
              key={tab}
              type="button"
              onClick={() => setCategory(tab)}
              aria-pressed={active}
              className={`rounded px-2.5 py-1.5 font-mono text-[11px] font-semibold transition-colors ${
                active
                  ? "bg-[#dc143c] text-[#ffffff] shadow-[0_0_12px_rgba(255,30,56,0.35)]"
                  : "border border-[#94a3b8]/25 bg-[#0b0b10] text-[#94a3b8] hover:border-[#ff4d6d]/50 hover:text-[#f5f2f0]"
              }`}
            >
              {tab}{" "}
              <span className="font-mono-tabular opacity-80">({countsByCategory[tab]})</span>
            </button>
          );
        })}
      </div>

      {/* Search + Outcome Filter Row */}
      <div className="flex flex-col justify-between gap-3 sm:flex-row sm:items-center">
        <div className="relative max-w-sm flex-1">
          <Search
            className="pointer-events-none absolute top-1/2 left-3 h-4 w-4 -translate-y-1/2 text-[#94a3b8]"
            aria-hidden="true"
          />
          <input
            type="search"
            value={query}
            onChange={(ev) => setQuery(ev.target.value)}
            placeholder="Filter 32 benchmarks (e.g. Palomar, DOIs, OEIS, TCB)..."
            aria-label="Filter 32 benchmarks"
            className="w-full rounded border border-[#94a3b8]/30 bg-[#0b0b10] py-1.5 pr-3 pl-9 font-mono text-xs text-[#f5f2f0] placeholder:text-[#94a3b8] focus:border-[#ff4d6d]"
          />
        </div>

        <div className="flex flex-wrap items-center gap-1.5 font-mono text-[11px]">
          {(
            [
              { id: "all", label: "All Outcomes" },
              { id: "win", label: `Win (${countsByOutcome.win})` },
              { id: "parity", label: `Parity (${countsByOutcome.parity})` },
              { id: "honest_loss", label: `Honest Loss (${countsByOutcome.honest_loss})` },
            ] as const
          ).map((o) => (
            <button
              key={o.id}
              type="button"
              onClick={() => setOutcomeFilter(o.id)}
              aria-pressed={outcomeFilter === o.id}
              className={`rounded px-2.5 py-1 transition-colors ${
                outcomeFilter === o.id
                  ? "border border-[#ff4d6d]/60 bg-[#7f0019]/40 font-semibold text-[#f5f2f0]"
                  : "border border-[#94a3b8]/20 bg-[#0b0b10] text-[#94a3b8] hover:text-[#f5f2f0]"
              }`}
            >
              {o.label}
            </button>
          ))}
        </div>
      </div>

      {/* Table */}
      <div className="hud-panel overflow-hidden rounded-lg">
        <div className="overflow-x-auto">
          <table className="w-full min-w-[760px] border-collapse text-left text-xs">
            <thead>
              <tr className="border-b border-[#94a3b8]/15 bg-[#0b0b10] font-mono text-[10px] uppercase tracking-wider text-[#94a3b8]">
                <th className="px-3.5 py-3">#</th>
                <th className="px-3.5 py-3">Domain &amp; Metric</th>
                <th className="px-3.5 py-3">0thernes (Public)</th>
                <th className="px-3.5 py-3">LTS Best</th>
                <th className="px-3.5 py-3">Standing</th>
                <th className="px-3.5 py-3 text-right">Verdict</th>
              </tr>
            </thead>
            <tbody className="divide-y divide-[#94a3b8]/10">
              {filtered.length === 0 ? (
                <tr>
                  <td colSpan={6} className="px-4 py-8 text-center font-mono text-[#94a3b8]">
                    No benchmark rows matched your active filters.
                  </td>
                </tr>
              ) : (
                filtered.map((row) => {
                  const badge =
                    row.outcome === "win"
                      ? {
                          label: copy.scorecard.winTag,
                          cls: "border-[#10b981]/45 bg-[#10b981]/15 text-[#34d399]",
                        }
                      : row.outcome === "parity"
                        ? {
                            label: copy.scorecard.parityTag,
                            cls: "border-[#94a3b8]/40 bg-[#94a3b8]/15 text-[#cbd5e1]",
                          }
                        : {
                            label: copy.scorecard.honestLossTag,
                            cls: "border-[#f59e0b]/45 bg-[#f59e0b]/15 text-[#fbbf24]",
                          };

                  return (
                    <tr
                      key={row.id}
                      className="transition-colors hover:bg-[#12121a]/80"
                    >
                      <td className="font-mono-tabular px-3.5 py-3 text-[#94a3b8]">
                        {String(row.id).padStart(2, "0")}
                      </td>
                      <td className="px-3.5 py-3">
                        <div className="font-mono text-[10px] uppercase tracking-wider text-[#ff4d6d]">
                          {row.domain}
                        </div>
                        <div className="mt-0.5 font-medium text-[#f5f2f0]">{row.metric}</div>
                      </td>
                      <td className="font-mono-tabular px-3.5 py-3 font-semibold text-[#f5f2f0]">
                        {row.othernes_public}
                      </td>
                      <td className="font-mono-tabular px-3.5 py-3 text-[#cbd5e1]">
                        {row.lts_best}
                      </td>
                      <td className="font-mono-tabular px-3.5 py-3 text-[#94a3b8]">
                        <div>{row.rank}</div>
                        <div className="text-[10px]">{row.percentile}</div>
                      </td>
                      <td className="px-3.5 py-3 text-right">
                        <span
                          className={`inline-block whitespace-nowrap rounded border px-2 py-0.5 font-mono text-[10px] font-bold tracking-wider ${badge.cls}`}
                        >
                          {badge.label}
                        </span>
                      </td>
                    </tr>
                  );
                })
              )}
            </tbody>
          </table>
        </div>
      </div>
    </div>
  );
}
