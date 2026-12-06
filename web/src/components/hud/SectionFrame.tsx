// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import type { ReactNode } from "react";

export interface SectionFrameProps {
  readonly id?: string | undefined;
  readonly eyebrow?: string | undefined;
  readonly title: string;
  readonly subtitle?: string | undefined;
  readonly badge?: string | undefined;
  readonly actions?: ReactNode | undefined;
  readonly variant?: "default" | "crimson" | "subtle" | undefined;
  readonly className?: string | undefined;
  readonly children: ReactNode;
}

export function SectionFrame({
  id,
  eyebrow,
  title,
  subtitle,
  badge,
  actions,
  variant = "default",
  className = "",
  children,
}: SectionFrameProps) {
  const surfaceClass =
    variant === "crimson"
      ? "hud-panel-crimson hud-reticle"
      : variant === "subtle"
        ? "border border-[#94a3b8]/15 bg-[#0b0b10]/85"
        : "hud-panel hud-reticle";

  return (
    <section
      id={id}
      className={`rounded-lg p-5 sm:p-7 ${surfaceClass} ${className}`}
    >
      <div className="mb-6 flex flex-col justify-between gap-4 border-b border-[#94a3b8]/15 pb-4 sm:flex-row sm:items-end">
        <div className="min-w-0 space-y-1.5">
          {eyebrow || badge ? (
            <div className="flex flex-wrap items-center gap-2">
              {eyebrow ? (
                <p className="font-mono text-[11px] font-semibold uppercase tracking-[0.18em] text-[#ff4d6d]">
                  {eyebrow}
                </p>
              ) : null}
              {badge ? (
                <span className="rounded border border-[#ff4d6d]/35 bg-[#7f0019]/35 px-2 py-0.5 font-mono text-[10px] font-semibold tracking-wider text-[#f5f2f0]">
                  {badge}
                </span>
              ) : null}
            </div>
          ) : null}
          <h2 className="font-display text-xl font-bold tracking-tight text-[#f5f2f0] sm:text-2xl">
            {title}
          </h2>
          {subtitle ? (
            <p className="max-w-3xl text-sm leading-relaxed text-[#94a3b8]">{subtitle}</p>
          ) : null}
        </div>
        {actions ? <div className="flex shrink-0 flex-wrap items-center gap-2">{actions}</div> : null}
      </div>

      <div className="min-w-0">{children}</div>
    </section>
  );
}
