// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import { AlertCircle, CheckCircle2, ChevronDown, ChevronUp, Scale } from "lucide-react";
import { useState } from "react";
import { useVoice } from "@/components/hud/VoiceContext";

export interface HonestBoundaryBannerProps {
  readonly compact?: boolean | undefined;
  readonly defaultExpanded?: boolean | undefined;
  readonly className?: string | undefined;
}

export function HonestBoundaryBanner({
  compact = false,
  defaultExpanded = false,
  className = "",
}: HonestBoundaryBannerProps) {
  const { copy } = useVoice();
  const [expanded, setExpanded] = useState(defaultExpanded || !compact);
  const hb = copy.honestBoundaries;

  return (
    <aside
      aria-label="Epistemic boundaries and where lefttosolve.com wins"
      className={`rounded-lg border border-[#f59e0b]/35 bg-[#12121a]/95 p-4 sm:p-5 ${className}`}
    >
      <div className="flex flex-col justify-between gap-3 sm:flex-row sm:items-center">
        <div className="flex items-start gap-3">
          <Scale className="mt-0.5 h-5 w-5 shrink-0 text-[#fbbf24]" aria-hidden="true" />
          <div className="space-y-1">
            <div className="flex flex-wrap items-center gap-2">
              <span className="font-mono text-xs font-bold uppercase tracking-[0.14em] text-[#fbbf24]">
                Epistemic Honesty &amp; Where lefttosolve.com Wins
              </span>
              <span className="rounded border border-[#f59e0b]/40 bg-[#f59e0b]/12 px-2 py-0.5 font-mono text-[10px] font-semibold text-[#fbbf24]">
                IDENTICAL IN ARENA &amp; REFEREE MODES
              </span>
            </div>
            <p className="text-xs leading-relaxed text-[#f5f2f0]">
              <strong>{hb.peerReviewNotice}.</strong> Grand Millennium / Mega-Atlas problems
              retired:{" "}
              <span className="font-mono-tabular font-semibold text-[#fbbf24]">
                {hb.grandProblemsRetired}
              </span>
              .
            </p>
          </div>
        </div>

        {compact ? (
          <button
            type="button"
            onClick={() => setExpanded((prev) => !prev)}
            aria-expanded={expanded}
            className="inline-flex shrink-0 items-center gap-1.5 self-start rounded border border-[#94a3b8]/30 bg-[#0b0b10] px-3 py-1.5 font-mono text-xs font-medium text-[#f5f2f0] hover:border-[#fbbf24]/60 sm:self-center"
          >
            <span>{expanded ? "Hide Details" : "Inspect LTS Wins & Parities"}</span>
            {expanded ? (
              <ChevronUp className="h-3.5 w-3.5" aria-hidden="true" />
            ) : (
              <ChevronDown className="h-3.5 w-3.5" aria-hidden="true" />
            )}
          </button>
        ) : null}
      </div>

      {expanded ? (
        <div className="mt-4 grid gap-4 border-t border-[#94a3b8]/15 pt-4 md:grid-cols-2">
          {/* Explicit LTS Wins */}
          <div className="space-y-2">
            <h3 className="flex items-center gap-1.5 font-mono text-xs font-semibold uppercase tracking-[0.12em] text-[#fbbf24]">
              <AlertCircle className="h-3.5 w-3.5" aria-hidden="true" />
              <span>Explicit Honest Losses (LTS Strictly Wins)</span>
            </h3>
            <ul className="space-y-1.5 text-xs leading-relaxed text-[#cbd5e1]">
              {hb.ltsWins.map((item) => (
                <li key={item} className="flex items-start gap-2">
                  <span className="mt-1.5 h-1.5 w-1.5 shrink-0 rounded-full bg-[#fbbf24]" aria-hidden="true" />
                  <span>{item}</span>
                </li>
              ))}
            </ul>
          </div>

          {/* Explicit Parities & Attribution */}
          <div className="space-y-3">
            <div className="space-y-2">
              <h3 className="flex items-center gap-1.5 font-mono text-xs font-semibold uppercase tracking-[0.12em] text-[#34d399]">
                <CheckCircle2 className="h-3.5 w-3.5" aria-hidden="true" />
                <span>Explicit Parities &amp; Fair Attribution</span>
              </h3>
              <ul className="space-y-1.5 text-xs leading-relaxed text-[#cbd5e1]">
                {hb.parityItems.map((item) => (
                  <li key={item} className="flex items-start gap-2">
                    <span className="mt-1.5 h-1.5 w-1.5 shrink-0 rounded-full bg-[#34d399]" aria-hidden="true" />
                    <span>{item}</span>
                  </li>
                ))}
              </ul>
            </div>
            <p className="rounded border border-[#94a3b8]/20 bg-[#0b0b10] p-3 text-xs leading-relaxed text-[#94a3b8]">
              {hb.attributionNote}
            </p>
          </div>
        </div>
      ) : null}
    </aside>
  );
}
