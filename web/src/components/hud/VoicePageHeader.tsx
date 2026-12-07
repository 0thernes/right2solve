// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import { ArrowRight, Flame, Scale } from "lucide-react";
import Link from "next/link";
import type { ReactNode } from "react";
import { useVoice } from "@/components/hud/VoiceContext";

export type VoiceHeaderSection =
  | "hero"
  | "scorecard"
  | "warRoom"
  | "errata"
  | "explorer"
  | "forensics"
  | "paper"
  | "verify";

export interface HeaderMetaPill {
  readonly label: string;
  readonly value: string;
  readonly tone?: "crimson" | "emerald" | "amber" | "steel" | undefined;
}

export interface VoicePageHeaderProps {
  readonly section: VoiceHeaderSection;
  readonly variant?: "crimson" | "default" | undefined;
  readonly metaPills?: readonly HeaderMetaPill[] | undefined;
  readonly useHeroActions?: boolean | undefined;
  readonly actions?: ReactNode | undefined;
  readonly className?: string | undefined;
}

const PILL_TONE: Record<NonNullable<HeaderMetaPill["tone"]>, string> = {
  crimson: "border-[#ff4d6d]/40 bg-[#7f0019]/30 text-[#f5f2f0]",
  emerald: "border-[#10b981]/40 bg-[#10b981]/12 text-[#34d399]",
  amber: "border-[#f59e0b]/40 bg-[#f59e0b]/12 text-[#fbbf24]",
  steel: "border-[#94a3b8]/25 bg-[#0b0b10] text-[#cbd5e1]",
};

export function VoicePageHeader({
  section,
  variant = "crimson",
  metaPills,
  useHeroActions = false,
  actions,
  className = "",
}: VoicePageHeaderProps) {
  const { mode, copy, toggleMode } = useVoice();

  const eyebrow =
    section === "hero" ? copy.hero.eyebrow : copy[section].eyebrow;
  const heading =
    section === "hero" ? copy.hero.headline : copy[section].title;
  const subheading =
    section === "hero" ? copy.hero.subheadline : copy[section].subtitle;

  const panelClass =
    variant === "crimson"
      ? "hud-panel-crimson hud-reticle"
      : "hud-panel hud-reticle";

  return (
    <section
      aria-labelledby="page-hero-heading"
      className={`rounded-lg p-5 sm:p-8 ${panelClass} ${className}`}
    >
      <div className="flex flex-wrap items-center justify-between gap-2.5">
        <p
          data-testid="voice-page-eyebrow"
          className="font-mono text-[11px] font-semibold uppercase tracking-[0.16em] text-[#ff4d6d]"
        >
          {eyebrow}
        </p>

        <button
          type="button"
          onClick={toggleMode}
          data-testid="voice-header-badge"
          className={`inline-flex items-center gap-1.5 rounded border px-2.5 py-1 font-mono text-[10px] font-bold tracking-[0.12em] transition-colors ${
            mode === "arena"
              ? "border-[#ff4d6d]/55 bg-[#dc143c]/25 text-[#ff4d6d] hover:bg-[#dc143c]/40"
              : "border-[#94a3b8]/45 bg-[#1e293b]/70 text-[#e2e8f0] hover:border-[#cbd5e1]"
          }`}
          title={copy.toggleLabel}
        >
          {mode === "arena" ? (
            <Flame className="h-3 w-3" aria-hidden="true" />
          ) : (
            <Scale className="h-3 w-3" aria-hidden="true" />
          )}
          <span>{copy.badgeLabel}</span>
        </button>
      </div>

      <h1
        id="page-hero-heading"
        data-testid="voice-page-heading"
        className={`font-display mt-3 font-bold tracking-tight text-[#f5f2f0] ${
          section === "hero"
            ? "hud-glow-text text-3xl leading-[1.08] sm:text-5xl"
            : "text-2xl leading-tight sm:text-4xl"
        }`}
      >
        {heading}
      </h1>

      <p
        data-testid="voice-page-subheading"
        className="mt-3 max-w-3xl text-sm leading-relaxed text-[#cbd5e1] sm:text-base"
      >
        {subheading}
      </p>

      {metaPills && metaPills.length > 0 ? (
        <div
          data-testid="voice-meta-pills"
          className="mt-5 flex flex-wrap gap-2"
        >
          {metaPills.map((pill) => {
            const tone = pill.tone ?? "steel";
            return (
              <div
                key={pill.label}
                className={`inline-flex items-center gap-1.5 rounded border px-2.5 py-1 font-mono text-[11px] ${PILL_TONE[tone]}`}
              >
                <span className="text-[#94a3b8]">{pill.label}:</span>
                <span className="font-mono-tabular font-bold text-[#f5f2f0]">
                  {pill.value}
                </span>
              </div>
            );
          })}
        </div>
      ) : null}

      {useHeroActions || actions ? (
        <div className="mt-6 flex flex-wrap items-center gap-3">
          {useHeroActions ? (
            <>
              <Link
                href="/scorecard"
                className="inline-flex items-center gap-2 rounded border border-[#ff4d6d] bg-[#dc143c] px-4 py-2.5 font-mono text-xs font-bold tracking-wider text-[#ffffff] shadow-[0_0_20px_rgba(255,30,56,0.35)] transition-colors hover:bg-[#ff1e38]"
              >
                <span>{copy.hero.primaryCta}</span>
                <ArrowRight className="h-3.5 w-3.5" aria-hidden="true" />
              </Link>
              <Link
                href="/audit"
                className="inline-flex items-center gap-2 rounded border border-[#94a3b8]/35 bg-[#0b0b10] px-4 py-2.5 font-mono text-xs font-semibold tracking-wider text-[#f5f2f0] transition-colors hover:border-[#ff4d6d]/65 hover:bg-[#12121a]"
              >
                <span>{copy.hero.secondaryCta}</span>
              </Link>
              <Link
                href="/verify"
                className="inline-flex items-center gap-1.5 rounded border border-[#10b981]/40 bg-[#10b981]/10 px-3.5 py-2.5 font-mono text-xs font-semibold tracking-wider text-[#34d399] transition-colors hover:bg-[#10b981]/20"
              >
                <span>Lean 4.35.0 Axioms</span>
              </Link>
            </>
          ) : null}
          {actions}
        </div>
      ) : null}
    </section>
  );
}
