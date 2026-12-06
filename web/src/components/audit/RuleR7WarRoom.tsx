// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import {
  ChevronDown,
  ChevronUp,
  ExternalLink,
  RotateCcw,
  Search,
  ShieldCheck,
} from "lucide-react";
import { useMemo, useState } from "react";
import { useVoice } from "@/components/hud/VoiceContext";
import { R7_CLASSES, type AuditFinding, type R7Class } from "@/lib/schemas";

const R7_DESCRIPTIONS: Readonly<Record<R7Class, string>> = {
  bug: "Defect in program logic",
  error: "Wrong artifact or failed execution",
  issue: "Weakness in something working",
  problem: "External obstacle outside code",
  concern: "Latent security/legal/cost risk",
  dilemma: "Trade-off requiring design decision",
  conflict: "Contradiction between rules/sources",
  gap: "Missing required artifact or feature",
  hole: "Missing check or safeguard",
  blindspot: "Unexamined assumption or edge case",
};

const R7_PILL_COLOR: Readonly<Record<R7Class, string>> = {
  bug: "border-[#ff1e38]/55 bg-[#7f0019]/40 text-[#ff4d6d]",
  error: "border-[#fb7185]/45 bg-[#881337]/30 text-[#fda4af]",
  issue: "border-[#f59e0b]/45 bg-[#78350f]/25 text-[#fbbf24]",
  problem: "border-[#f97316]/45 bg-[#7c2d12]/25 text-[#fdba74]",
  concern: "border-[#eab308]/45 bg-[#713f12]/25 text-[#fde047]",
  dilemma: "border-[#38bdf8]/45 bg-[#0c4a6e]/25 text-[#7dd3fc]",
  conflict: "border-[#c084fc]/45 bg-[#581c87]/25 text-[#d8b4fe]",
  gap: "border-[#94a3b8]/45 bg-[#1e293b]/55 text-[#e2e8f0]",
  hole: "border-[#ef4444]/60 bg-[#7f1d1d]/40 text-[#fca5a5]",
  blindspot: "border-[#14b8a6]/45 bg-[#134e4a]/30 text-[#5eead4]",
};

const SEVERITY_BADGE: Readonly<Record<AuditFinding["severity"], string>> = {
  critical: "border-[#ff1e38]/65 bg-[#dc143c]/25 text-[#ff4d6d]",
  high: "border-[#f59e0b]/50 bg-[#f59e0b]/15 text-[#fbbf24]",
  medium: "border-[#94a3b8]/35 bg-[#1e293b]/55 text-[#cbd5e1]",
};

export interface RuleR7WarRoomProps {
  readonly findings: readonly AuditFinding[];
  readonly initialDomain?: "all" | "math_formal" | "cyber_web" | undefined;
  readonly className?: string | undefined;
}

export function RuleR7WarRoom({
  findings,
  initialDomain = "all",
  className = "",
}: RuleR7WarRoomProps) {
  const { copy } = useVoice();
  const [domain, setDomain] = useState<"all" | "math_formal" | "cyber_web">(initialDomain);
  const [r7Class, setR7Class] = useState<"all" | R7Class>("all");
  const [severity, setSeverity] = useState<"all" | AuditFinding["severity"]>("all");
  const [query, setQuery] = useState("");
  const [expandedIds, setExpandedIds] = useState<ReadonlySet<string>>(
    () => new Set(findings.slice(0, 2).map((f) => f.id)),
  );

  const domainCounts = useMemo(() => {
    let mathFormal = 0;
    let cyberWeb = 0;
    for (const f of findings) {
      if (f.domain === "math_formal") mathFormal += 1;
      else cyberWeb += 1;
    }
    return { all: findings.length, math_formal: mathFormal, cyber_web: cyberWeb };
  }, [findings]);

  const classCounts = useMemo(() => {
    const map: Record<R7Class, number> = {
      bug: 0,
      error: 0,
      issue: 0,
      problem: 0,
      concern: 0,
      dilemma: 0,
      conflict: 0,
      gap: 0,
      hole: 0,
      blindspot: 0,
    };
    for (const f of findings) {
      if (domain !== "all" && f.domain !== domain) continue;
      map[f.r7_class] += 1;
    }
    return map;
  }, [findings, domain]);

  const filtered = useMemo(() => {
    const q = query.trim().toLowerCase();
    return findings.filter((f) => {
      if (domain !== "all" && f.domain !== domain) return false;
      if (r7Class !== "all" && f.r7_class !== r7Class) return false;
      if (severity !== "all" && f.severity !== severity) return false;
      if (q.length > 0) {
        const hay =
          `${f.id} ${f.r7_class} ${f.severity} ${f.title} ${f.evidence_summary} ${f.r2s_defense} ${f.source_anchor}`.toLowerCase();
        if (!hay.includes(q)) return false;
      }
      return true;
    });
  }, [findings, domain, r7Class, severity, query]);

  const toggleCard = (id: string) => {
    setExpandedIds((prev) => {
      const next = new Set(prev);
      if (next.has(id)) next.delete(id);
      else next.add(id);
      return next;
    });
  };

  const resetFilters = () => {
    setDomain("all");
    setR7Class("all");
    setSeverity("all");
    setQuery("");
  };

  const hasFilters =
    domain !== "all" || r7Class !== "all" || severity !== "all" || query.trim().length > 0;

  return (
    <div className={`space-y-5 ${className}`}>
      {/* Control Deck */}
      <div className="hud-panel space-y-4 rounded-lg p-4">
        {/* Domain Tabs */}
        <div className="flex flex-wrap items-center justify-between gap-2">
          <div className="flex flex-wrap items-center gap-1.5" role="group" aria-label="Audit domain filter">
            {(
              [
                { id: "all", label: `ALL ${domainCounts.all}` },
                { id: "math_formal", label: `MATH & FORMAL ${domainCounts.math_formal}` },
                { id: "cyber_web", label: `CYBER, SRE & WEB ${domainCounts.cyber_web}` },
              ] as const
            ).map((tab) => (
              <button
                key={tab.id}
                type="button"
                onClick={() => setDomain(tab.id)}
                aria-pressed={domain === tab.id}
                className={`rounded px-3 py-1.5 font-mono text-xs font-bold tracking-wider transition-colors ${
                  domain === tab.id
                    ? "bg-[#dc143c] text-[#f5f2f0] shadow-[0_0_12px_rgba(255,30,56,0.4)]"
                    : "border border-[#94a3b8]/25 bg-[#0b0b10] text-[#94a3b8] hover:border-[#ff4d6d]/50 hover:text-[#f5f2f0]"
                }`}
              >
                {tab.label}
              </button>
            ))}
          </div>

          <div className="flex flex-wrap items-center gap-1.5 font-mono text-[11px]">
            <button
              type="button"
              onClick={() => setExpandedIds(new Set(filtered.map((f) => f.id)))}
              className="rounded border border-[#94a3b8]/25 bg-[#0b0b10] px-2.5 py-1 text-[#cbd5e1] hover:border-[#ff4d6d]/50"
            >
              Expand Visible
            </button>
            <button
              type="button"
              onClick={() => setExpandedIds(new Set())}
              className="rounded border border-[#94a3b8]/25 bg-[#0b0b10] px-2.5 py-1 text-[#cbd5e1] hover:border-[#ff4d6d]/50"
            >
              Collapse All
            </button>
            {hasFilters ? (
              <button
                type="button"
                onClick={resetFilters}
                className="inline-flex items-center gap-1 rounded border border-[#ff4d6d]/50 bg-[#7f0019]/35 px-2.5 py-1 text-[#f5f2f0]"
              >
                <RotateCcw className="h-3 w-3" aria-hidden="true" />
                <span>Reset</span>
              </button>
            ) : null}
          </div>
        </div>

        {/* All 10 Rule R7 Class Pills */}
        <div className="space-y-1.5">
          <div className="font-mono text-[10px] uppercase tracking-[0.14em] text-[#94a3b8]">
            Build Standard Rule R7 Single-Class Taxonomy (10 Strictly Mutually Exclusive Classes)
          </div>
          <div className="flex flex-wrap gap-1.5" role="group" aria-label="Rule R7 class filter">
            <button
              type="button"
              onClick={() => setR7Class("all")}
              aria-pressed={r7Class === "all"}
              className={`rounded border px-2.5 py-1 font-mono text-[11px] font-semibold transition-colors ${
                r7Class === "all"
                  ? "border-[#ff4d6d] bg-[#dc143c] text-[#f5f2f0]"
                  : "border-[#94a3b8]/25 bg-[#0b0b10] text-[#94a3b8] hover:text-[#f5f2f0]"
              }`}
            >
              all ({domain === "all" ? findings.length : domainCounts[domain]})
            </button>
            {R7_CLASSES.map((cls) => {
              const active = r7Class === cls;
              return (
                <button
                  key={cls}
                  type="button"
                  title={R7_DESCRIPTIONS[cls]}
                  onClick={() => setR7Class(active ? "all" : cls)}
                  aria-pressed={active}
                  className={`rounded border px-2.5 py-1 font-mono text-[11px] font-semibold transition-colors ${
                    active
                      ? "border-[#f5f2f0] bg-[#dc143c] text-[#f5f2f0]"
                      : `${R7_PILL_COLOR[cls]} opacity-85 hover:opacity-100`
                  }`}
                >
                  {cls}{" "}
                  <span className="font-mono-tabular opacity-85">({classCounts[cls]})</span>
                </button>
              );
            })}
          </div>
        </div>

        {/* Severity + Search Row */}
        <div className="flex flex-col justify-between gap-3 border-t border-[#94a3b8]/15 pt-3 sm:flex-row sm:items-center">
          <div className="relative max-w-md flex-1">
            <Search
              className="pointer-events-none absolute top-1/2 left-3 h-4 w-4 -translate-y-1/2 text-[#94a3b8]"
              aria-hidden="true"
            />
            <input
              type="search"
              value={query}
              onChange={(ev) => setQuery(ev.target.value)}
              placeholder="Search 52 findings (e.g. CSP, /countries, autoImplicit, MF-01, CW-17)..."
              aria-label="Search Rule R7 forensic findings"
              className="w-full rounded border border-[#94a3b8]/30 bg-[#050507] py-1.5 pr-3 pl-9 font-mono text-xs text-[#f5f2f0] placeholder:text-[#64748b] focus:border-[#ff4d6d]"
            />
          </div>

          <div className="flex flex-wrap items-center gap-1.5 font-mono text-[11px]">
            {(["all", "critical", "high", "medium"] as const).map((sev) => (
              <button
                key={sev}
                type="button"
                onClick={() => setSeverity(sev)}
                aria-pressed={severity === sev}
                className={`rounded border px-2.5 py-1 uppercase transition-colors ${
                  severity === sev
                    ? "border-[#ff4d6d] bg-[#7f0019]/45 font-bold text-[#f5f2f0]"
                    : "border-[#94a3b8]/25 bg-[#0b0b10] text-[#94a3b8] hover:text-[#f5f2f0]"
                }`}
              >
                {sev}
              </button>
            ))}
            <span className="font-mono-tabular pl-2 text-[#94a3b8]">
              {filtered.length} / {findings.length} shown
            </span>
          </div>
        </div>
      </div>

      {/* Findings List */}
      {filtered.length === 0 ? (
        <div className="hud-panel rounded-lg p-8 text-center font-mono text-xs text-[#94a3b8]">
          No findings matched the active filters.
        </div>
      ) : (
        <div className="space-y-2.5">
          {filtered.map((finding) => {
            const isOpen = expandedIds.has(finding.id);
            const safeUrl = finding.source_anchor.startsWith("https://")
              ? finding.source_anchor
              : null;

            return (
              <article
                key={finding.id}
                className={`overflow-hidden rounded-lg border transition-colors ${
                  isOpen
                    ? "border-[#ff4d6d]/45 bg-[#12121a]"
                    : "border-[#94a3b8]/18 bg-[#0b0b10] hover:border-[#ff4d6d]/35"
                }`}
              >
                <button
                  type="button"
                  onClick={() => toggleCard(finding.id)}
                  aria-expanded={isOpen}
                  className="flex w-full items-start justify-between gap-3 px-4 py-3.5 text-left"
                >
                  <div className="min-w-0 space-y-1.5">
                    <div className="flex flex-wrap items-center gap-1.5 font-mono text-[10px]">
                      <span className="font-mono-tabular font-bold text-[#ff4d6d]">
                        {finding.id}
                      </span>
                      <span
                        className={`rounded border px-1.5 py-0.5 font-bold uppercase ${R7_PILL_COLOR[finding.r7_class]}`}
                      >
                        {finding.r7_class}
                      </span>
                      <span
                        className={`rounded border px-1.5 py-0.5 font-bold uppercase ${SEVERITY_BADGE[finding.severity]}`}
                      >
                        {finding.severity}
                      </span>
                      <span className="rounded border border-[#94a3b8]/25 bg-[#050507] px-1.5 py-0.5 uppercase text-[#94a3b8]">
                        {finding.domain === "math_formal" ? "Math & Formal" : "Cyber / SRE / Web"}
                      </span>
                    </div>
                    <h3 className="text-sm font-semibold leading-snug text-[#f5f2f0]">
                      {finding.title}
                    </h3>
                  </div>

                  <span className="mt-1 shrink-0 text-[#94a3b8]">
                    {isOpen ? (
                      <ChevronUp className="h-4 w-4" aria-hidden="true" />
                    ) : (
                      <ChevronDown className="h-4 w-4" aria-hidden="true" />
                    )}
                  </span>
                </button>

                {isOpen ? (
                  <div className="space-y-3 border-t border-[#94a3b8]/15 bg-[#050507]/70 px-4 py-4 text-xs">
                    <div className="space-y-1">
                      <p className="font-mono text-[10px] font-semibold uppercase tracking-[0.14em] text-[#94a3b8]">
                        Primary Forensic Evidence ({finding.r7_class}:{" "}
                        {R7_DESCRIPTIONS[finding.r7_class]})
                      </p>
                      <p className="leading-relaxed text-[#f5f2f0]">{finding.evidence_summary}</p>
                    </div>

                    <div className="flex flex-wrap items-center gap-2 font-mono text-[11px]">
                      <span className="text-[#94a3b8]">Source Anchor:</span>
                      {safeUrl ? (
                        <a
                          href={safeUrl}
                          target="_blank"
                          rel="noopener noreferrer"
                          className="inline-flex items-center gap-1 break-all text-[#ff4d6d] hover:underline"
                        >
                          <span>{safeUrl}</span>
                          <ExternalLink className="h-3 w-3 shrink-0" aria-hidden="true" />
                        </a>
                      ) : (
                        <code className="text-[#cbd5e1]">{finding.source_anchor}</code>
                      )}
                    </div>

                    <div className="rounded-md border border-[#10b981]/35 bg-[#10b981]/10 p-3">
                      <p className="flex items-center gap-1.5 font-mono text-[10px] font-bold uppercase tracking-[0.14em] text-[#34d399]">
                        <ShieldCheck className="h-3.5 w-3.5" aria-hidden="true" />
                        <span>{copy.warRoom.defenseHeading}</span>
                      </p>
                      <p className="mt-1 leading-relaxed text-[#e2e8f0]">{finding.r2s_defense}</p>
                    </div>
                  </div>
                ) : null}
              </article>
            );
          })}
        </div>
      )}
    </div>
  );
}
