// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import { ExternalLink, FileText, Filter, Search, ShieldAlert } from "lucide-react";
import { useMemo, useState } from "react";
import { useVoice } from "@/components/hud/VoiceContext";
import type {
  ErrataCategory,
  FrozenMonograph,
  LtsErrataIssue,
} from "@/lib/schemas";

interface ErrataLedgerClientProps {
  readonly issues: readonly LtsErrataIssue[];
  readonly monographs: readonly FrozenMonograph[];
  readonly countsByCategory: Readonly<Record<string, number>>;
  readonly auditorProfileUrl: string;
  readonly githubIssuesUrl: string;
}

const CATEGORY_META: Readonly<
  Record<ErrataCategory, { label: string; shortLabel: string; badgeClass: string }>
> = {
  loophole: {
    label: "Loophole / Mis-statement",
    shortLabel: "Loophole",
    badgeClass: "border-[#ff4d6d]/50 bg-[#7f0019]/35 text-[#ff8fa3]",
  },
  settled: {
    label: "Already Settled Elsewhere",
    shortLabel: "Settled",
    badgeClass: "border-[#f59e0b]/45 bg-[#f59e0b]/15 text-[#fbbf24]",
  },
  overwrite: {
    label: "Post-Review Golf Overwrite",
    shortLabel: "Overwrite",
    badgeClass: "border-[#ec4899]/45 bg-[#ec4899]/15 text-[#f472b6]",
  },
  wiki_ledger: {
    label: "Wiki & Ledger Integrity",
    shortLabel: "Wiki/Ledger",
    badgeClass: "border-[#38bdf8]/45 bg-[#38bdf8]/15 text-[#7dd3fc]",
  },
  infra_checker: {
    label: "Checker & Governance Bug",
    shortLabel: "Infra/Checker",
    badgeClass: "border-[#10b981]/45 bg-[#10b981]/15 text-[#34d399]",
  },
};

const ALL_CATEGORIES: readonly ErrataCategory[] = [
  "loophole",
  "settled",
  "overwrite",
  "wiki_ledger",
  "infra_checker",
];

function formatBytes(bytes: number): string {
  return `${(bytes / 1024).toFixed(1)} KiB`;
}

export function ErrataLedgerClient({
  issues,
  monographs,
  countsByCategory,
  auditorProfileUrl,
  githubIssuesUrl,
}: ErrataLedgerClientProps) {
  const { copy } = useVoice();
  const [selectedCategory, setSelectedCategory] = useState<"all" | ErrataCategory>("all");
  const [selectedKind, setSelectedKind] = useState<"all" | "review_report" | "infra_bug">("all");
  const [query, setQuery] = useState("");

  const filtered = useMemo(() => {
    const q = query.trim().toLowerCase();
    return issues.filter((item) => {
      if (selectedCategory !== "all" && item.category !== selectedCategory) return false;
      if (selectedKind !== "all" && item.issue_kind !== selectedKind) return false;
      if (q) {
        const hay = `#${item.number} ${item.target_id} ${item.category} ${item.title}`.toLowerCase();
        return hay.includes(q);
      }
      return true;
    });
  }, [issues, selectedCategory, selectedKind, query]);

  return (
    <div className="space-y-8">
      {/* Live Non-PR Policy & Auditor Links Bar */}
      <div className="flex flex-wrap items-center justify-between gap-3 rounded-lg border border-[#ff4d6d]/35 bg-[#0b0b10] px-4 py-3">
        <div className="flex items-center gap-2.5 text-xs text-[#cbd5e1]">
          <ShieldAlert className="h-4 w-4 shrink-0 text-[#ff4d6d]" aria-hidden="true" />
          <span>
            <strong className="font-mono text-[#f5f2f0]">0 Pull Requests Policy:</strong> Every
            report below is a sanctioned non-PR GitHub Issue filed by{" "}
            <code className="font-mono text-[#ff4d6d]">@0thernes</code> directly on{" "}
            <code className="font-mono text-[#cbd5e1]">lefttosolve2/open-math-agents</code>.
          </span>
        </div>
        <div className="flex flex-wrap items-center gap-2">
          <a
            href={auditorProfileUrl}
            target="_blank"
            rel="noopener noreferrer"
            className="inline-flex items-center gap-1.5 rounded border border-[#10b981]/45 bg-[#10b981]/12 px-3 py-1.5 font-mono text-[11px] font-semibold text-[#34d399] transition-colors hover:bg-[#10b981]/25"
          >
            <span>lefttosolve.com/a/0thernes</span>
            <ExternalLink className="h-3 w-3" aria-hidden="true" />
          </a>
          <a
            href={githubIssuesUrl}
            target="_blank"
            rel="noopener noreferrer"
            className="inline-flex items-center gap-1.5 rounded border border-[#ff4d6d]/50 bg-[#7f0019]/35 px-3 py-1.5 font-mono text-[11px] font-semibold text-[#f5f2f0] transition-colors hover:bg-[#dc143c]"
          >
            <span>All 43 Live GitHub Issues</span>
            <ExternalLink className="h-3 w-3" aria-hidden="true" />
          </a>
        </div>
      </div>

      {/* Filter Controls */}
      <div className="space-y-3 rounded-lg border border-[#94a3b8]/20 bg-[#0b0b10] p-4">
        <div className="flex flex-col gap-3 md:flex-row md:items-center md:justify-between">
          <div className="relative flex-1">
            <Search
              className="pointer-events-none absolute top-1/2 left-3 h-4 w-4 -translate-y-1/2 text-[#94a3b8]"
              aria-hidden="true"
            />
            <input
              type="search"
              value={query}
              onChange={(e) => setQuery(e.target.value)}
              placeholder="Filter by problem ID (e.g. mo-474314, wp-cycle-double-cover), issue #, or keyword..."
              aria-label="Filter live errata issues"
              className="w-full rounded border border-[#94a3b8]/30 bg-[#050507] py-2 pr-3 pl-9 font-mono text-xs text-[#f5f2f0] placeholder:text-[#64748b] focus:border-[#ff4d6d] focus:outline-none"
            />
          </div>

          <div
            role="group"
            aria-label="Filter by issue type"
            className="flex shrink-0 items-center gap-1 rounded border border-[#94a3b8]/25 bg-[#050507] p-1 font-mono text-[11px]"
          >
            {(
              [
                ["all", `All (${issues.length})`],
                [
                  "review_report",
                  `Review: (${issues.filter((i) => i.issue_kind === "review_report").length})`,
                ],
                [
                  "infra_bug",
                  `Infra/Checker (${issues.filter((i) => i.issue_kind === "infra_bug").length})`,
                ],
              ] as const
            ).map(([val, label]) => (
              <button
                key={val}
                type="button"
                onClick={() => setSelectedKind(val)}
                aria-pressed={selectedKind === val}
                className={`rounded px-2.5 py-1 font-semibold transition-colors ${
                  selectedKind === val
                    ? "bg-[#dc143c] text-[#ffffff]"
                    : "text-[#94a3b8] hover:text-[#f5f2f0]"
                }`}
              >
                {label}
              </button>
            ))}
          </div>
        </div>

        <div className="flex flex-wrap items-center gap-1.5">
          <span className="mr-1 inline-flex items-center gap-1 font-mono text-[10px] uppercase tracking-wider text-[#94a3b8]">
            <Filter className="h-3 w-3" aria-hidden="true" />
            Category:
          </span>
          <button
            type="button"
            onClick={() => setSelectedCategory("all")}
            aria-pressed={selectedCategory === "all"}
            className={`rounded border px-2.5 py-1 font-mono text-[11px] font-semibold transition-colors ${
              selectedCategory === "all"
                ? "border-[#ff4d6d] bg-[#7f0019]/45 text-[#ffffff]"
                : "border-[#94a3b8]/25 bg-[#050507] text-[#94a3b8] hover:text-[#f5f2f0]"
            }`}
          >
            All ({issues.length})
          </button>
          {ALL_CATEGORIES.map((cat) => {
            const meta = CATEGORY_META[cat];
            const active = selectedCategory === cat;
            return (
              <button
                key={cat}
                type="button"
                onClick={() => setSelectedCategory(cat)}
                aria-pressed={active}
                className={`rounded border px-2.5 py-1 font-mono text-[11px] font-semibold transition-colors ${
                  active
                    ? "border-[#ff4d6d] bg-[#7f0019]/45 text-[#ffffff]"
                    : "border-[#94a3b8]/25 bg-[#050507] text-[#94a3b8] hover:text-[#f5f2f0]"
                }`}
              >
                {meta.shortLabel} ({countsByCategory[cat] ?? 0})
              </button>
            );
          })}
        </div>
      </div>

      {/* Live Issue Cards */}
      <div className="space-y-2.5">
        <p className="font-mono text-xs text-[#94a3b8]">
          Showing <span className="font-bold text-[#f5f2f0]">{filtered.length}</span> of{" "}
          <span className="font-bold text-[#f5f2f0]">{issues.length}</span> live GitHub Issues
          filed by <code className="text-[#ff4d6d]">@0thernes</code>
        </p>

        {filtered.length === 0 ? (
          <div className="rounded-lg border border-[#94a3b8]/20 bg-[#0b0b10] p-6 text-center font-mono text-xs text-[#94a3b8]">
            No live issues match the current filter.
          </div>
        ) : (
          <div className="grid gap-2.5">
            {filtered.map((item) => {
              const catMeta = CATEGORY_META[item.category];
              return (
                <article
                  key={item.number}
                  className="flex flex-col justify-between gap-3 rounded-lg border border-[#94a3b8]/20 bg-[#0b0b10] p-4 transition-colors hover:border-[#ff4d6d]/45 sm:flex-row sm:items-center"
                >
                  <div className="min-w-0 space-y-1.5">
                    <div className="flex flex-wrap items-center gap-2 font-mono text-[11px]">
                      <a
                        href={item.url}
                        target="_blank"
                        rel="noopener noreferrer"
                        className="font-bold text-[#ff4d6d] hover:underline"
                      >
                        #{item.number}
                      </a>
                      <code className="rounded bg-[#12121a] px-1.5 py-0.5 text-[#f5f2f0]">
                        {item.target_id}
                      </code>
                      <span
                        className={`rounded border px-2 py-0.5 text-[10px] font-semibold uppercase tracking-wide ${catMeta.badgeClass}`}
                      >
                        {catMeta.shortLabel}
                      </span>
                      {item.labeled_review_report ? (
                        <span className="rounded border border-[#10b981]/40 bg-[#10b981]/12 px-2 py-0.5 text-[10px] font-semibold text-[#34d399]">
                          review-report tallied
                        </span>
                      ) : null}
                      <span className="text-[10px] text-[#64748b]">
                        {item.created_utc.replace("T", " ").replace("Z", " UTC")}
                      </span>
                    </div>
                    <h3 className="text-sm font-medium leading-snug text-[#f5f2f0] break-words">
                      {item.title}
                    </h3>
                  </div>

                  <a
                    href={item.url}
                    target="_blank"
                    rel="noopener noreferrer"
                    className="inline-flex shrink-0 items-center justify-center gap-1.5 rounded border border-[#94a3b8]/30 bg-[#050507] px-3 py-1.5 font-mono text-[11px] font-semibold text-[#cbd5e1] transition-colors hover:border-[#ff4d6d]/60 hover:text-[#ffffff]"
                  >
                    <span>Inspect Issue</span>
                    <ExternalLink className="h-3 w-3" aria-hidden="true" />
                  </a>
                </article>
              );
            })}
          </div>
        )}
      </div>

      {/* 8 Frozen Publication Monographs & Formal Errata Suites */}
      <div className="space-y-3 pt-2">
        <h2 className="font-display text-lg font-bold tracking-tight text-[#f5f2f0] sm:text-xl">
          {copy.errata.monographsHeading}
        </h2>
        <div className="grid gap-3 md:grid-cols-2">
          {monographs.map((pdf) => (
            <div
              key={pdf.filename}
              className="flex flex-col justify-between gap-3 rounded-lg border border-[#94a3b8]/20 bg-[#0b0b10] p-4"
            >
              <div className="space-y-1.5">
                <div className="flex items-start justify-between gap-2">
                  <span className="inline-flex items-center gap-1.5 font-mono text-[11px] font-semibold text-[#ff4d6d]">
                    <FileText className="h-3.5 w-3.5 shrink-0" aria-hidden="true" />
                    <span>{formatBytes(pdf.bytes)}</span>
                  </span>
                  <code className="font-mono text-[10px] text-[#64748b]">
                    SHA-256: {pdf.sha256.slice(0, 16)}…
                  </code>
                </div>
                <h3 className="font-display text-sm font-bold text-[#f5f2f0]">{pdf.title}</h3>
                <p className="text-xs leading-relaxed text-[#94a3b8]">{pdf.scope}</p>
              </div>
              <div className="flex flex-wrap items-center justify-between gap-2 border-t border-[#94a3b8]/15 pt-2.5 font-mono text-[11px]">
                <code className="truncate text-[10px] text-[#64748b]">{pdf.source_path}</code>
                <a
                  href={pdf.github_url}
                  target="_blank"
                  rel="noopener noreferrer"
                  className="inline-flex items-center gap-1 font-semibold text-[#34d399] hover:underline"
                >
                  <span>View Frozen PDF</span>
                  <ExternalLink className="h-3 w-3" aria-hidden="true" />
                </a>
              </div>
            </div>
          ))}
        </div>
      </div>
    </div>
  );
}
