// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import { useVoice } from "@/components/hud/VoiceContext";

export interface KpiItem {
  readonly id: string;
  readonly label: string;
  readonly value: string;
  readonly detail: string;
  readonly tone?: "crimson" | "emerald" | "amber" | "steel" | undefined;
}

export const DEFAULT_UNIFIED_KPIS: readonly KpiItem[] = [
  {
    id: "proved-theorems",
    label: "Lean 4.35.0 Theorems",
    value: "227,377",
    detail: "7.7× LTS #1 · 6 Kernels · 94.1% 0-Mathlib",
    tone: "crimson",
  },
  {
    id: "ormec-dominance",
    label: "Standard ORMEC",
    value: "83.33",
    detail: "vs 26.84 LTS #1 · Proved ∀ wC ≤ 50%",
    tone: "emerald",
  },
  {
    id: "lts-noise",
    label: "LTS Non-Confirmed Pts",
    value: "87.19%",
    detail: "831,889 / 954,140 pts pending/known/bogus",
    tone: "crimson",
  },
  {
    id: "scholarly-dois",
    label: "Tier-I Papers / DOIs",
    value: "40 / 34",
    detail: "57/57 SWHIDs · 66 PDFs · LTS /papers: 0",
    tone: "emerald",
  },
  {
    id: "r7-findings",
    label: "Rule R7 Findings",
    value: "52",
    detail: "32 Formal/Math · 20 Passive Web/SRE",
    tone: "crimson",
  },
  {
    id: "grand-problems",
    label: "Grand Problems Retired",
    value: "0 / 2,000",
    detail: "Explicit Honest Parity (Not Peer Reviewed)",
    tone: "amber",
  },
] as const;

export interface KpiStripProps {
  readonly items?: readonly KpiItem[] | undefined;
  readonly showHeading?: boolean | undefined;
  readonly className?: string | undefined;
}

const TONE_ACCENT: Record<NonNullable<KpiItem["tone"]>, string> = {
  crimson: "border-t-[#ff1e38] text-[#ff4d6d]",
  emerald: "border-t-[#10b981] text-[#34d399]",
  amber: "border-t-[#f59e0b] text-[#fbbf24]",
  steel: "border-t-[#94a3b8] text-[#cbd5e1]",
};

export function KpiStrip({
  items = DEFAULT_UNIFIED_KPIS,
  showHeading = true,
  className = "",
}: KpiStripProps) {
  const { copy } = useVoice();

  return (
    <section
      data-testid="kpi-strip"
      aria-label={copy.kpiStrip.title}
      className={className}
    >
      {showHeading ? (
        <div className="mb-3 flex flex-col justify-between gap-1 sm:flex-row sm:items-baseline">
          <h2 className="font-mono text-xs font-semibold uppercase tracking-[0.16em] text-[#ff4d6d]">
            {copy.kpiStrip.title}
          </h2>
          <p className="font-mono text-[11px] text-[#94a3b8]">{copy.kpiStrip.subtitle}</p>
        </div>
      ) : null}

      <div className="grid grid-cols-2 gap-3 md:grid-cols-3 lg:grid-cols-6">
        {items.map((item) => {
          const tone = item.tone ?? "crimson";
          const accent = TONE_ACCENT[tone];
          return (
            <div
              key={item.id}
              className={`hud-panel min-w-0 rounded-md border-t-2 p-3.5 transition-colors hover:border-[#ff4d6d]/40 ${accent.split(" ")[0] ?? ""}`}
            >
              <p className="truncate font-mono text-[10px] font-semibold uppercase tracking-[0.12em] text-[#94a3b8]">
                {item.label}
              </p>
              <p className="font-mono-tabular mt-1.5 text-xl font-bold tracking-tight text-[#f5f2f0] sm:text-2xl">
                {item.value}
              </p>
              <p className="mt-1 text-[11px] leading-snug text-[#94a3b8]">{item.detail}</p>
            </div>
          );
        })}
      </div>
    </section>
  );
}
