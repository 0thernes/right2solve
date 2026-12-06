// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import { ArrowRight, ShieldCheck } from "lucide-react";
import Link from "next/link";
import { SectionFrame } from "@/components/hud/SectionFrame";
import { useVoice } from "@/components/hud/VoiceContext";
import type { AuditFinding } from "@/lib/schemas";

export interface WarRoomExcerptsProps {
  readonly excerpts: readonly AuditFinding[];
  readonly totalCount: number;
  readonly mathCount: number;
  readonly cyberCount: number;
}

const SEVERITY_BADGE: Readonly<Record<AuditFinding["severity"], string>> = {
  critical: "border-[#ff1e38]/65 bg-[#dc143c]/25 text-[#ff4d6d]",
  high: "border-[#f59e0b]/50 bg-[#f59e0b]/15 text-[#fbbf24]",
  medium: "border-[#94a3b8]/35 bg-[#1e293b]/55 text-[#cbd5e1]",
};

export function WarRoomExcerpts({
  excerpts,
  totalCount,
  mathCount,
  cyberCount,
}: WarRoomExcerptsProps) {
  const { copy } = useVoice();

  return (
    <SectionFrame
      eyebrow={copy.warRoom.eyebrow}
      title={copy.warRoom.title}
      subtitle={copy.warRoom.subtitle}
      badge={`${mathCount} FORMAL · ${cyberCount} WEB/SRE`}
      actions={
        <Link
          href="/audit"
          className="inline-flex items-center gap-1.5 rounded border border-[#ff4d6d]/60 bg-[#7f0019]/40 px-3.5 py-2 font-mono text-xs font-semibold text-[#f5f2f0] transition-colors hover:bg-[#dc143c]"
        >
          <span>Inspect All {totalCount} Findings</span>
          <ArrowRight className="h-3.5 w-3.5" aria-hidden="true" />
        </Link>
      }
    >
      <div className="grid gap-4 md:grid-cols-2 lg:grid-cols-3">
        {excerpts.map((item) => (
          <article
            key={item.id}
            className="flex flex-col justify-between rounded-md border border-[#94a3b8]/20 bg-[#0b0b10] p-4 transition-colors hover:border-[#ff4d6d]/45"
          >
            <div className="space-y-2.5">
              <div className="flex flex-wrap items-center gap-1.5 font-mono text-[10px] font-bold uppercase">
                <span className="rounded border border-[#94a3b8]/25 bg-[#12121a] px-2 py-0.5 text-[#f5f2f0]">
                  {item.id}
                </span>
                <span className="rounded border border-[#ff4d6d]/40 bg-[#7f0019]/30 px-2 py-0.5 text-[#ff4d6d]">
                  {item.r7_class}
                </span>
                <span
                  className={`rounded border px-2 py-0.5 ${SEVERITY_BADGE[item.severity]}`}
                >
                  {item.severity}
                </span>
                <span className="ml-auto text-[#94a3b8]">
                  {item.domain === "math_formal" ? "MATH/FORMAL" : "CYBER/WEB"}
                </span>
              </div>

              <h3 className="font-display text-sm font-bold leading-snug text-[#f5f2f0]">
                {item.title}
              </h3>

              <p className="text-xs leading-relaxed text-[#94a3b8]">
                {item.evidence_summary}
              </p>
            </div>

            <div className="mt-4 rounded border border-[#10b981]/30 bg-[#10b981]/8 p-2.5">
              <p className="flex items-center gap-1.5 font-mono text-[10px] font-semibold uppercase tracking-wider text-[#34d399]">
                <ShieldCheck className="h-3 w-3 shrink-0" aria-hidden="true" />
                <span>{copy.warRoom.defenseHeading}</span>
              </p>
              <p className="mt-1 text-[11px] leading-relaxed text-[#cbd5e1]">
                {item.r2s_defense}
              </p>
            </div>
          </article>
        ))}
      </div>
    </SectionFrame>
  );
}
