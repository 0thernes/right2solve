// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import {
  Award,
  CheckCircle2,
  ExternalLink,
  GitCommit,
  Layers,
  Search,
  ShieldAlert,
  ShieldCheck,
} from "lucide-react";
import { useMemo, useState } from "react";
import { SectionFrame } from "@/components/hud/SectionFrame";
import { useVoice } from "@/components/hud/VoiceContext";
import type { BridgeRecord, PaperRecord } from "@/lib/schemas";

export interface ExternalResolutionItem {
  readonly id: string;
  readonly archive_id: string;
  readonly target: string;
  readonly result: string;
  readonly doi: string | null;
}

export interface PalomarLiveEntry {
  readonly archive_id: string;
  readonly slug: string;
  readonly palomar_id: string;
  readonly palomar_url: string;
  readonly doi: string | null;
}

export interface PalomarInProgress {
  readonly submitted: readonly {
    readonly slug: string;
    readonly palomar_id: string;
    readonly status: string;
  }[];
  readonly wave5_remediations: readonly string[];
}

export interface CorpusExplorerClientProps {
  readonly papers: readonly PaperRecord[];
  readonly bridges: readonly BridgeRecord[];
  readonly ledgerByKind: Readonly<Record<string, number>>;
  readonly ledgerTotal: number;
  readonly externalResolutions: readonly ExternalResolutionItem[];
  readonly palomarLiveEntries: readonly PalomarLiveEntry[];
  readonly palomarInProgress: PalomarInProgress;
}

type CorpusFilter = "all" | "tier1" | "tier2" | "palomar" | "zero_mathlib";
type CorpusSort = "id" | "theorems" | "kernels" | "date";

const DOI_PATTERN = /^10\.\d{4,9}\/[^\s<>"]+$/;

const LEDGER_CLASS_LABELS: Readonly<Record<string, { label: string; desc: string; color: string }>> = {
  A: { label: "Class A", desc: "Strict External Open Resolutions", color: "#10b981" },
  B: { label: "Class B", desc: "New Frontier Theorems & Bounds", color: "#ff4d6d" },
  C: { label: "Class C", desc: "Published Errata & Refutations", color: "#f59e0b" },
  D: { label: "Class D", desc: "Pending / Unverified (0 Active)", color: "#64748b" },
  E: { label: "Class E", desc: "Machine-Checked Bridges & Atlases", color: "#38bdf8" },
  F: { label: "Class F", desc: "Biophysical / Systems Invariants", color: "#c084fc" },
};

function safeHttps(url: string | undefined | null): string | null {
  if (!url) return null;
  return url.startsWith("https://") ? url : null;
}

function safeDoiHref(doi: string | null | undefined): string | null {
  if (!doi || !DOI_PATTERN.test(doi)) return null;
  return `https://doi.org/${encodeURI(doi)}`;
}

export function CorpusExplorerClient({
  papers,
  bridges,
  ledgerByKind,
  ledgerTotal,
  externalResolutions,
  palomarLiveEntries,
  palomarInProgress,
}: CorpusExplorerClientProps) {
  const { copy } = useVoice();
  const [filter, setFilter] = useState<CorpusFilter>("all");
  const [sortBy, setSortBy] = useState<CorpusSort>("id");
  const [query, setQuery] = useState("");
  const [showAllMobile, setShowAllMobile] = useState(false);

  const palomarUrlByArchiveId = useMemo(() => {
    const map = new Map<string, PalomarLiveEntry>();
    for (const entry of palomarLiveEntries) {
      map.set(entry.archive_id, entry);
    }
    return map;
  }, [palomarLiveEntries]);

  const counts = useMemo(() => {
    let tier1 = 0;
    let tier2 = 0;
    let palomar = 0;
    let zeroMathlib = 0;
    for (const p of papers) {
      if (p.tier === "tier1") tier1 += 1;
      else tier2 += 1;
      if (p.palomar_id || palomarUrlByArchiveId.has(p.id)) palomar += 1;
      if (p.zero_mathlib) zeroMathlib += 1;
    }
    return { all: papers.length, tier1, tier2, palomar, zeroMathlib };
  }, [papers, palomarUrlByArchiveId]);

  const filteredPapers = useMemo(() => {
    const q = query.trim().toLowerCase();
    const list = papers.filter((p) => {
      if (filter === "tier1" && p.tier !== "tier1") return false;
      if (filter === "tier2" && p.tier !== "tier2") return false;
      if (filter === "palomar" && !p.palomar_id && !palomarUrlByArchiveId.has(p.id)) return false;
      if (filter === "zero_mathlib" && !p.zero_mathlib) return false;
      if (q.length > 0) {
        const hay =
          `${p.id} ${p.slug} ${p.title} ${p.domain ?? ""} ${p.zenodo_doi ?? ""} ${p.palomar_id ?? ""} ${p.commit_sha}`.toLowerCase();
        if (!hay.includes(q)) return false;
      }
      return true;
    });

    const sorted = [...list];
    if (sortBy === "theorems") {
      sorted.sort((a, b) => b.lean_theorems - a.lean_theorems || a.id.localeCompare(b.id));
    } else if (sortBy === "kernels") {
      sorted.sort((a, b) => b.kernels - a.kernels || b.lean_theorems - a.lean_theorems);
    } else if (sortBy === "date") {
      sorted.sort((a, b) => (b.date ?? "").localeCompare(a.date ?? "") || a.id.localeCompare(b.id));
    } else {
      sorted.sort((a, b) => a.id.localeCompare(b.id));
    }
    return sorted;
  }, [papers, filter, sortBy, query, palomarUrlByArchiveId]);

  const ledgerKeys = ["A", "B", "C", "D", "E", "F"] as const;

  return (
    <div className="space-y-8">
      {/* 1. Interactive 57-Entry Sovereign Corpus Table */}
      <SectionFrame
        eyebrow="COMMIT-PINNED REGISTRY (0THERNES-RESEARCH-ARCHIVE@FAF49D4)"
        title="40 Tier-I Papers & 17 Tier-II Audited Builds"
        subtitle="Every repository is pinned to an immutable 40-char git commit SHA and Software Heritage SWHID (57/57), with 34 live Zenodo DOIs and 15 live Palomar v0.4 Registry verifications."
        badge={`${filteredPapers.length} / ${papers.length} SHOWN`}
      >
        <div className="space-y-4">
          {/* Controls */}
          <div className="flex flex-col gap-3 rounded-md border border-[#94a3b8]/20 bg-[#0b0b10] p-3.5 lg:flex-row lg:items-center lg:justify-between">
            <div className="flex flex-wrap gap-1.5" role="group" aria-label="Corpus tier filter">
              {(
                [
                  { id: "all", label: `ALL (${counts.all})` },
                  { id: "tier1", label: `TIER-I PAPERS (${counts.tier1})` },
                  { id: "tier2", label: `TIER-II BUILDS (${counts.tier2})` },
                  { id: "palomar", label: `PALOMAR LIVE (${counts.palomar})` },
                  { id: "zero_mathlib", label: `0-MATHLIB (${counts.zeroMathlib})` },
                ] as const
              ).map((tab) => (
                <button
                  key={tab.id}
                  type="button"
                  onClick={() => setFilter(tab.id)}
                  aria-pressed={filter === tab.id}
                  className={`rounded px-2.5 py-1.5 font-mono text-[11px] font-semibold transition-colors ${
                    filter === tab.id
                      ? "bg-[#dc143c] text-[#ffffff]"
                      : "border border-[#94a3b8]/25 bg-[#12121a] text-[#94a3b8] hover:text-[#f5f2f0]"
                  }`}
                >
                  {tab.label}
                </button>
              ))}
            </div>

            <div className="flex flex-wrap items-center gap-2">
              <div className="relative flex-1 sm:w-64 sm:flex-none">
                <Search
                  className="pointer-events-none absolute left-2.5 top-1/2 h-3.5 w-3.5 -translate-y-1/2 text-[#94a3b8]"
                  aria-hidden="true"
                />
                <input
                  type="search"
                  value={query}
                  onChange={(e) => setQuery(e.target.value)}
                  placeholder="Search ID, title, DOI, domain..."
                  aria-label="Filter corpus entries"
                  className="w-full rounded border border-[#94a3b8]/25 bg-[#12121a] py-1.5 pl-8 pr-3 font-mono text-xs text-[#f5f2f0] placeholder:text-[#94a3b8] focus:border-[#ff4d6d] focus:outline-none"
                />
              </div>

              <label className="flex items-center gap-1.5 font-mono text-[11px] text-[#94a3b8]">
                <span>Sort:</span>
                <select
                  value={sortBy}
                  onChange={(e) => setSortBy(e.target.value as CorpusSort)}
                  aria-label="Sort corpus entries"
                  className="rounded border border-[#94a3b8]/25 bg-[#12121a] px-2 py-1.5 font-mono text-xs text-[#f5f2f0]"
                >
                  <option value="id">Archive ID</option>
                  <option value="theorems">Lean Theorems ↓</option>
                  <option value="kernels">Kernels ↓</option>
                  <option value="date">Date ↓</option>
                </select>
              </label>
            </div>
          </div>

          {/* Desktop Table */}
          <div className="hidden max-h-[620px] overflow-auto rounded-lg border border-[#94a3b8]/20 bg-[#0b0b10] md:block">
            <table className="w-full min-w-[860px] border-collapse text-left">
              <thead className="sticky top-0 z-10 bg-[#12121a]">
                <tr className="border-b border-[#94a3b8]/20 font-mono text-[10px] uppercase tracking-[0.12em] text-[#94a3b8]">
                  <th className="px-3 py-2.5">Archive ID</th>
                  <th className="px-3 py-2.5">Work &amp; Domain</th>
                  <th className="px-3 py-2.5 text-right">Theorems</th>
                  <th className="px-3 py-2.5">TCB / Kernels</th>
                  <th className="px-3 py-2.5">Provenance (DOI · SWHID · Palomar)</th>
                </tr>
              </thead>
              <tbody className="divide-y divide-[#94a3b8]/12 text-xs">
                {filteredPapers.map((p) => {
                  const doiHref = safeDoiHref(p.zenodo_doi);
                  const repoHref = safeHttps(p.repo_url);
                  const palomarLive = palomarUrlByArchiveId.get(p.id);
                  const palomarHref = safeHttps(palomarLive?.palomar_url);

                  return (
                    <tr key={p.id} className="transition-colors hover:bg-[#12121a]/75">
                      <td className="whitespace-nowrap px-3 py-3 align-top font-mono">
                        <span className="block font-bold text-[#f5f2f0]">{p.id}</span>
                        <span
                          className={`mt-1 inline-block rounded px-1.5 py-0.5 text-[9px] font-semibold uppercase ${
                            p.tier === "tier1"
                              ? "border border-[#ff4d6d]/40 bg-[#7f0019]/30 text-[#ff4d6d]"
                              : "border border-[#38bdf8]/40 bg-[#0c4a6e]/30 text-[#7dd3fc]"
                          }`}
                        >
                          {p.tier === "tier1" ? "Tier-I" : "Tier-II"}
                        </span>
                        <span className="mt-1 block text-[10px] text-[#94a3b8]">
                          {p.version} · {p.commit_sha.slice(0, 7)}
                        </span>
                      </td>

                      <td className="max-w-md px-3 py-3 align-top">
                        <p className="font-medium leading-snug text-[#f5f2f0]">{p.title}</p>
                        <div className="mt-1 flex flex-wrap items-center gap-2 font-mono text-[10px] text-[#94a3b8]">
                          {p.domain ? <span>{p.domain}</span> : null}
                          {repoHref ? (
                            <a
                              href={repoHref}
                              target="_blank"
                              rel="noopener noreferrer"
                              className="inline-flex items-center gap-1 text-[#ff4d6d] hover:underline"
                            >
                              <span>{p.slug}</span>
                              <ExternalLink className="h-2.5 w-2.5" aria-hidden="true" />
                            </a>
                          ) : null}
                        </div>
                      </td>

                      <td className="font-mono-tabular whitespace-nowrap px-3 py-3 text-right align-top font-mono font-bold text-[#f5f2f0]">
                        {p.lean_theorems.toLocaleString("en-US")}
                      </td>

                      <td className="whitespace-nowrap px-3 py-3 align-top font-mono text-[10px]">
                        <div className="flex flex-col gap-1">
                          <span
                            className={`inline-flex w-fit items-center rounded border px-1.5 py-0.5 font-semibold ${
                              p.kernels >= 6
                                ? "border-[#10b981]/45 bg-[#10b981]/15 text-[#34d399]"
                                : p.kernels >= 1
                                  ? "border-[#94a3b8]/30 bg-[#12121a] text-[#cbd5e1]"
                                  : "border-[#94a3b8]/25 bg-[#12121a] text-[#94a3b8]"
                            }`}
                          >
                            {p.kernels} {p.kernels === 1 ? "kernel" : "kernels"}
                          </span>
                          <span
                            className={`inline-flex w-fit items-center rounded border px-1.5 py-0.5 ${
                              p.zero_mathlib
                                ? "border-[#10b981]/35 bg-[#10b981]/10 text-[#34d399]"
                                : "border-[#f59e0b]/35 bg-[#f59e0b]/10 text-[#fbbf24]"
                            }`}
                          >
                            {p.zero_mathlib
                              ? "0-Mathlib"
                              : p.kernels === 0 && p.lean_theorems === 0
                                ? "Non-Lean"
                                : "Mathlib"}
                          </span>
                        </div>
                      </td>

                      <td className="px-3 py-3 align-top font-mono text-[10px]">
                        <div className="flex flex-wrap gap-1.5">
                          {doiHref && p.zenodo_doi ? (
                            <a
                              href={doiHref}
                              target="_blank"
                              rel="noopener noreferrer"
                              className="inline-flex items-center gap-1 rounded border border-[#10b981]/45 bg-[#10b981]/12 px-2 py-0.5 text-[#34d399] hover:bg-[#10b981]/25"
                            >
                              <span>DOI {p.zenodo_doi}</span>
                              <ExternalLink className="h-2.5 w-2.5" aria-hidden="true" />
                            </a>
                          ) : (
                            <span className="rounded border border-[#94a3b8]/20 bg-[#12121a] px-2 py-0.5 text-[#94a3b8]">
                              Git + SWHID Pinned
                            </span>
                          )}

                          {palomarHref && palomarLive ? (
                            <a
                              href={palomarHref}
                              target="_blank"
                              rel="noopener noreferrer"
                              className="inline-flex items-center gap-1 rounded border border-[#ff4d6d]/45 bg-[#7f0019]/30 px-2 py-0.5 text-[#ff4d6d] hover:bg-[#dc143c]/35"
                            >
                              <ShieldCheck className="h-2.5 w-2.5" aria-hidden="true" />
                              <span>{palomarLive.palomar_id}</span>
                            </a>
                          ) : null}
                        </div>
                        {p.swhid ? (
                          <p className="mt-1 truncate max-w-[260px] text-[#94a3b8]" title={p.swhid}>
                            {p.swhid}
                          </p>
                        ) : null}
                      </td>
                    </tr>
                  );
                })}
              </tbody>
            </table>
          </div>

          {/* Mobile Card List (< md) */}
          <div className="grid gap-3 md:hidden">
            {(showAllMobile ? filteredPapers : filteredPapers.slice(0, 20)).map((p) => {
              const doiHref = safeDoiHref(p.zenodo_doi);
              const palomarLive = palomarUrlByArchiveId.get(p.id);
              const tcbLabel = p.zero_mathlib
                ? "0-Mathlib"
                : p.kernels === 0 && p.lean_theorems === 0
                  ? "Non-Lean"
                  : "Mathlib";
              return (
                <article
                  key={p.id}
                  className="rounded-md border border-[#94a3b8]/20 bg-[#0b0b10] p-3.5 text-xs"
                >
                  <div className="flex flex-wrap items-center justify-between gap-2 font-mono text-[10px]">
                    <span className="font-bold text-[#ff4d6d]">{p.id}</span>
                    <span className="font-mono-tabular text-[#f5f2f0]">
                      {p.lean_theorems.toLocaleString("en-US")} thms · {p.kernels}K
                    </span>
                  </div>
                  <p className="mt-1.5 font-medium leading-snug text-[#f5f2f0]">{p.title}</p>
                  <div className="mt-2 flex flex-wrap gap-1.5 font-mono text-[10px]">
                    <span className="rounded border border-[#94a3b8]/25 bg-[#12121a] px-1.5 py-0.5 text-[#cbd5e1]">
                      {tcbLabel}
                    </span>
                    {doiHref && p.zenodo_doi ? (
                      <a
                        href={doiHref}
                        target="_blank"
                        rel="noopener noreferrer"
                        className="rounded border border-[#10b981]/40 bg-[#10b981]/12 px-1.5 py-0.5 text-[#34d399]"
                      >
                        DOI
                      </a>
                    ) : null}
                    {palomarLive ? (
                      <span className="rounded border border-[#ff4d6d]/40 bg-[#7f0019]/30 px-1.5 py-0.5 text-[#ff4d6d]">
                        Palomar Live
                      </span>
                    ) : null}
                  </div>
                </article>
              );
            })}
            {filteredPapers.length > 20 ? (
              <div className="flex flex-col items-start gap-2 pt-1">
                <button
                  type="button"
                  onClick={() => setShowAllMobile((prev) => !prev)}
                  aria-expanded={showAllMobile}
                  className="rounded border border-[#ff4d6d]/60 bg-[#dc143c] px-3.5 py-2 font-mono text-xs font-semibold text-[#ffffff] transition-colors hover:bg-[#ff1e38]"
                >
                  {showAllMobile ? "Show Top 20" : `Show All ${filteredPapers.length} Entries`}
                </button>
                <p className="font-mono text-[11px] text-[#94a3b8]">
                  {showAllMobile
                    ? `Showing all ${filteredPapers.length} matching entries.`
                    : `Showing top 20 of ${filteredPapers.length} matching entries on compact mobile view.`}
                </p>
              </div>
            ) : null}
          </div>
        </div>
      </SectionFrame>

      {/* 2. 120-Result Ledger Class Distribution (A/B/C/D/E/F) */}
      <SectionFrame
        eyebrow="RESULTS_LEDGER.JSON TAXONOMY"
        title={`${ledgerTotal}-Result Audited Ledger Class Distribution (A–F)`}
        subtitle="Zero Tier-I pending items (Class D = 0). Every ledger claim separates strict external open-problem resolutions (Class A) from original frontier theorems, errata, and systems invariants."
      >
        <div className="space-y-4">
          {/* Proportional Stacked Bar */}
          <div
            className="flex h-3.5 w-full overflow-hidden rounded-full border border-[#94a3b8]/25 bg-[#050507]"
            role="img"
            aria-label="Proportional distribution of 120 audited ledger results across classes A through F"
          >
            {ledgerKeys.map((k) => {
              const count = ledgerByKind[k] ?? 0;
              if (count === 0) return null;
              const pct = (count / Math.max(1, ledgerTotal)) * 100;
              const meta = LEDGER_CLASS_LABELS[k];
              return (
                <div
                  key={k}
                  style={{ width: `${pct}%`, backgroundColor: meta?.color ?? "#94a3b8" }}
                  title={`${meta?.label ?? k}: ${count} (${pct.toFixed(1)}%)`}
                />
              );
            })}
          </div>

          <div className="grid grid-cols-2 gap-3 sm:grid-cols-3 lg:grid-cols-6">
            {ledgerKeys.map((k) => {
              const count = ledgerByKind[k] ?? 0;
              const meta = LEDGER_CLASS_LABELS[k];
              return (
                <div
                  key={k}
                  className="rounded-md border border-[#94a3b8]/20 bg-[#0b0b10] p-3"
                >
                  <div className="flex items-center justify-between font-mono text-xs">
                    <span className="font-bold text-[#f5f2f0]">{meta?.label ?? k}</span>
                    <span
                      className="h-2.5 w-2.5 rounded-full"
                      style={{ backgroundColor: meta?.color ?? "#94a3b8" }}
                      aria-hidden="true"
                    />
                  </div>
                  <p className="font-mono-tabular mt-1.5 text-2xl font-bold text-[#f5f2f0]">
                    {count}
                  </p>
                  <p className="mt-0.5 text-[11px] leading-snug text-[#94a3b8]">
                    {meta?.desc ?? ""}
                  </p>
                </div>
              );
            })}
          </div>
        </div>
      </SectionFrame>

      {/* 3. 9 Strict External Open-Problem Resolutions & Mazzotta Erratum */}
      <SectionFrame
        eyebrow="EXTERNAL FRONTIER DISCOVERY"
        title="9 Strict External Open-Problem Resolutions & Mazzotta 198 vs 202 Erratum"
        subtitle="Individually exceeding the entire Top-25 lefttosolve.com confirmed research sum (9 strict vs 8 across all 25 LTS leaders combined), including the published order-3 Pentagon erratum correcting Mazzotta (2020/2025)."
        badge="9 STRICT RESOLUTIONS"
      >
        <div className="grid gap-3 md:grid-cols-2 lg:grid-cols-3">
          {externalResolutions.map((res) => {
            const doiHref = safeDoiHref(res.doi);
            const isErratum = res.id === "E9";
            return (
              <article
                key={res.id}
                className={`flex flex-col justify-between rounded-md border p-4 ${
                  isErratum
                    ? "border-[#f59e0b]/45 bg-[#12121a]"
                    : "border-[#94a3b8]/20 bg-[#0b0b10]"
                }`}
              >
                <div className="space-y-2">
                  <div className="flex items-center justify-between gap-2 font-mono text-[10px]">
                    <span className="inline-flex items-center gap-1 font-bold text-[#ff4d6d]">
                      <Award className="h-3.5 w-3.5" aria-hidden="true" />
                      <span>
                        {res.id} · {res.archive_id}
                      </span>
                    </span>
                    {isErratum ? (
                      <span className="rounded border border-[#f59e0b]/50 bg-[#f59e0b]/15 px-1.5 py-0.5 font-semibold text-[#fbbf24]">
                        ERRATUM
                      </span>
                    ) : null}
                  </div>
                  <h3 className="font-display text-sm font-bold text-[#f5f2f0]">
                    {res.target}
                  </h3>
                  <p className="text-xs leading-relaxed text-[#cbd5e1]">{res.result}</p>
                </div>

                <div className="mt-3 border-t border-[#94a3b8]/15 pt-2.5 font-mono text-[10px]">
                  {doiHref && res.doi ? (
                    <a
                      href={doiHref}
                      target="_blank"
                      rel="noopener noreferrer"
                      className="inline-flex items-center gap-1 text-[#34d399] hover:underline"
                    >
                      <span>DOI: {res.doi}</span>
                      <ExternalLink className="h-2.5 w-2.5" aria-hidden="true" />
                    </a>
                  ) : (
                    <span className="text-[#94a3b8]">Commit + SWHID archived in 0thernes-research-archive</span>
                  )}
                </div>
              </article>
            );
          })}
        </div>
      </SectionFrame>

      {/* 4. 4 Sovereign LTS Lean 4.35.0 Bridges */}
      <SectionFrame
        eyebrow="CROSS-VERIFICATION BRIDGES"
        title={copy.explorer.bridgesHeading}
        subtitle="Four commit-pinned Lean 4.35.0 bridge modules directly engaging public lefttosolve.com / open-math-agents targets — each carrying an explicit unhedged honesty boundary."
        badge={`${bridges.length} SOVEREIGN BRIDGES`}
      >
        <div className="grid gap-4 lg:grid-cols-2">
          {bridges.map((b) => (
            <article
              key={b.id}
              className="flex flex-col justify-between rounded-md border border-[#ff4d6d]/30 bg-[#0b0b10] p-4"
            >
              <div className="space-y-2.5">
                <div className="flex flex-wrap items-center justify-between gap-2 font-mono text-[11px]">
                  <span className="font-bold text-[#f5f2f0]">{b.id}</span>
                  <div className="flex items-center gap-1.5">
                    <span className="rounded border border-[#ff4d6d]/40 bg-[#7f0019]/30 px-2 py-0.5 text-[10px] text-[#ff4d6d]">
                      {b.archive_id} · {b.ledger_ref}
                    </span>
                    <span className="rounded border border-[#10b981]/40 bg-[#10b981]/12 px-2 py-0.5 text-[10px] text-[#34d399]">
                      [{b.axioms}]
                    </span>
                  </div>
                </div>

                <p className="font-mono text-xs text-[#38bdf8]">
                  Target: {b.lts_target}
                </p>

                <p className="text-xs leading-relaxed text-[#cbd5e1]">{b.summary}</p>

                <p className="flex flex-wrap items-center gap-2 font-mono text-[10px] text-[#94a3b8]">
                  <GitCommit className="h-3.5 w-3.5 text-[#ff4d6d]" aria-hidden="true" />
                  <span>
                    {b.repo}@{b.commit_sha.slice(0, 8)}
                  </span>
                  <span className="text-[#94a3b8]">·</span>
                  <code className="break-all text-[#cbd5e1]">{b.file}</code>
                </p>
              </div>

              <div className="mt-4 rounded border border-[#f59e0b]/35 bg-[#f59e0b]/10 p-3">
                <p className="flex items-center gap-1.5 font-mono text-[10px] font-bold uppercase tracking-wider text-[#fbbf24]">
                  <ShieldAlert className="h-3.5 w-3.5 shrink-0" aria-hidden="true" />
                  <span>Explicit Honesty Boundary</span>
                </p>
                <p className="mt-1 text-[11px] leading-relaxed text-[#cbd5e1]">
                  {b.honesty_boundary}
                </p>
              </div>
            </article>
          ))}
        </div>
      </SectionFrame>

      {/* 5. Palomar v0.4 Registry Status */}
      <SectionFrame
        eyebrow="INDEPENDENT PALOMAR REGISTRY (V0.4)"
        title={`Palomar v0.4 Registry Status: ${palomarLiveEntries.length} Live Entries`}
        subtitle="External challenge/solution comparator checks independent of the author's machine, plus transparent tracking of queued submissions and wave-5 remediations."
      >
        <div className="space-y-4">
          <div className="grid gap-2.5 sm:grid-cols-2 lg:grid-cols-3">
            {palomarLiveEntries.map((entry) => {
              const href = safeHttps(entry.palomar_url);
              return (
                <div
                  key={entry.palomar_id}
                  className="flex items-center justify-between gap-2 rounded border border-[#10b981]/30 bg-[#0b0b10] px-3 py-2.5 font-mono text-[11px]"
                >
                  <div className="min-w-0">
                    <p className="truncate font-semibold text-[#f5f2f0]">{entry.slug}</p>
                    <p className="truncate text-[10px] text-[#34d399]">{entry.palomar_id}</p>
                  </div>
                  {href ? (
                    <a
                      href={href}
                      target="_blank"
                      rel="noopener noreferrer"
                      aria-label={`Open Palomar entry ${entry.palomar_id}`}
                      className="shrink-0 rounded border border-[#10b981]/40 bg-[#10b981]/12 p-1.5 text-[#34d399] hover:bg-[#10b981]/25"
                    >
                      <ExternalLink className="h-3.5 w-3.5" aria-hidden="true" />
                    </a>
                  ) : (
                    <CheckCircle2 className="h-4 w-4 shrink-0 text-[#34d399]" aria-hidden="true" />
                  )}
                </div>
              );
            })}
          </div>

          <div className="grid gap-3 md:grid-cols-2">
            <div className="rounded border border-[#38bdf8]/30 bg-[#0b0b10] p-3.5 font-mono text-xs">
              <p className="flex items-center gap-1.5 text-[10px] font-bold uppercase tracking-wider text-[#38bdf8]">
                <Layers className="h-3.5 w-3.5" aria-hidden="true" />
                <span>In-Flight Verification ({palomarInProgress.submitted.length})</span>
              </p>
              <ul className="mt-2 space-y-1 text-[11px] text-[#cbd5e1]">
                {palomarInProgress.submitted.map((s) => (
                  <li key={s.palomar_id}>
                    {s.slug} — <span className="text-[#38bdf8]">{s.palomar_id}</span> ({s.status})
                  </li>
                ))}
              </ul>
            </div>

            <div className="rounded border border-[#f59e0b]/30 bg-[#0b0b10] p-3.5 font-mono text-xs">
              <p className="text-[10px] font-bold uppercase tracking-wider text-[#fbbf24]">
                Wave-5 Remediations Queued ({palomarInProgress.wave5_remediations.length})
              </p>
              <p className="mt-2 text-[11px] text-[#cbd5e1]">
                {palomarInProgress.wave5_remediations.join(" · ")}
              </p>
            </div>
          </div>
        </div>
      </SectionFrame>
    </div>
  );
}
