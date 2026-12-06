// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import { Check, Copy, ShieldCheck, Terminal } from "lucide-react";
import { useMemo, useState } from "react";

/**
 * Verbatim copy of `lean/AXIOMS_VERBATIM.txt` (48 audited theorems, 0 Classical.choice, 0 sorry).
 * Server pages may also pass freshly read disk contents via `axiomsText`.
 */
export const VERBATIM_AXIOMS_DEFAULT = `'Right2SolveScoring.fidelityPts_le_200' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.asoi_le_1000' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.fvtai_le_1000' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.rsei_le_1000' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.rcti_le_1000' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.ormec1000_le_100000' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.nat_log2_mono' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.asoi_mono_pdfs' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.fvtai_mono_kernels' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.fvtai_mono_theorems' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.rsei_mono_oracles' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.rcti_mono_raw' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.othernes_scores_exact' does not depend on any axioms
'Right2SolveScoring.lts_benchmarks_scores_exact' does not depend on any axioms
'Right2SolveScoring.othernes_beats_all_standard' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.othernes_gt_3x_all_standard' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.simplex_dominance_sufficient' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.componentwise_strict_dominance' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.othernes_dominates_simplex_le50' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.lts_total_proofs_eq' does not depend on any axioms
'Right2SolveScoring.lts_total_points_eq' does not depend on any axioms
'Right2SolveScoring.lts_non_confirmed_points_gt_871_per_mille' does not depend on any axioms
'Right2SolveScoring.lts_open_review_total_eq' does not depend on any axioms
'Right2SolveScoring.lts_flagged_gt_230_per_mille' does not depend on any axioms
'Right2SolveScoring.lts_arxiv_non_novel_gt_944_per_mille' does not depend on any axioms
'Right2SolveScoring.lts_wikipedia_zero_confirmed' does not depend on any axioms
'Right2SolveScoring.lts_daily_velocity_conservation' does not depend on any axioms
'Right2SolveScoring.lts_polarity_and_community_conservation' does not depend on any axioms
'Right2SolveScoring.NonVacuity.nonvac_standard_weights_admissible' does not depend on any axioms
'Right2SolveScoring.NonVacuity.nonvac_simplex_corner_weights_admissible' does not depend on any axioms
'Right2SolveScoring.NonVacuity.nonvac_othernes_valid_and_saturates_asoi' does not depend on any axioms
'Right2SolveScoring.NonVacuity.nonvac_all_entities_valid' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.NonVacuity.nonvac_lts_benchmarks_nonempty' does not depend on any axioms
'Right2SolveScoring.NonVacuity.nonvac_fidelity_edge_branches' does not depend on any axioms
'Right2SolveScoring.NonVacuity.nonvac_dominance_witness' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.AdversarialTests.jleguina_beats_othernes_at_pure_rcti' does not depend on any axioms
'Right2SolveScoring.AdversarialTests.marcusbuffett_beats_othernes_at_pure_rcti' does not depend on any axioms
'Right2SolveScoring.AdversarialTests.not_simplex_dominance_at_wC_100' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.AdversarialTests.not_simplex_dominance_at_wC_51' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.AdversarialTests.refute_asoi_tighter_cap_999' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.AdversarialTests.refute_ormec_tighter_cap_99999' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.AdversarialTests.refute_lts_all_positive_fidelity' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.Palomar.p01_subindex_and_ormec_bounds' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.Palomar.p02_monotonicity_laws' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.Palomar.p03_othernes_exact_and_3x_standard_dominance' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.Palomar.p04_othernes_dominates_simplex_le50' depends on axioms: [propext, Quot.sound]
'Right2SolveScoring.Palomar.p05_lts_ledger_conservation_and_noise_bounds' does not depend on any axioms
'Right2SolveScoring.Palomar.p06_nonvacuity_and_honest_crossover_boundaries' depends on axioms: [propext, Quot.sound]`;

type AxiomFilter = "all" | "zero" | "propext" | "palomar";

export interface AxiomReceiptBlockProps {
  readonly axiomsText?: string | undefined;
  readonly title?: string | undefined;
  readonly className?: string | undefined;
}

export function AxiomReceiptBlock({
  axiomsText = VERBATIM_AXIOMS_DEFAULT,
  title = "lean/AXIOMS_VERBATIM.txt — Lean 4.35.0 Kernel #print axioms",
  className = "",
}: AxiomReceiptBlockProps) {
  const [filter, setFilter] = useState<AxiomFilter>("all");
  const [copied, setCopied] = useState(false);

  const lines = useMemo(
    () =>
      axiomsText
        .split(/\r?\n/)
        .map((l) => l.trim())
        .filter(Boolean),
    [axiomsText],
  );

  const stats = useMemo(() => {
    let zeroAxiom = 0;
    let classicalCount = 0;
    let sorryCount = 0;
    for (const line of lines) {
      if (line.includes("does not depend on any axioms")) zeroAxiom += 1;
      if (line.includes("Classical.choice")) classicalCount += 1;
      if (line.includes("sorryAx")) sorryCount += 1;
    }
    return {
      total: lines.length,
      zeroAxiom,
      classicalCount,
      sorryCount,
    };
  }, [lines]);

  const filteredLines = useMemo(() => {
    if (filter === "zero") {
      return lines.filter((l) => l.includes("does not depend on any axioms"));
    }
    if (filter === "propext") {
      return lines.filter((l) => l.includes("[propext, Quot.sound]"));
    }
    if (filter === "palomar") {
      return lines.filter(
        (l) => l.includes(".Palomar.") || l.includes(".AdversarialTests.") || l.includes(".NonVacuity."),
      );
    }
    return lines;
  }, [filter, lines]);

  const handleCopy = async () => {
    try {
      await navigator.clipboard.writeText(axiomsText);
      setCopied(true);
      window.setTimeout(() => setCopied(false), 2000);
    } catch {
      setCopied(false);
    }
  };

  return (
    <div className={`hud-panel overflow-hidden rounded-lg ${className}`}>
      {/* Header */}
      <div className="flex flex-wrap items-center justify-between gap-2 border-b border-[#94a3b8]/15 bg-[#0b0b10] px-4 py-3">
        <div className="flex items-center gap-2">
          <Terminal className="h-4 w-4 text-[#ff4d6d]" aria-hidden="true" />
          <span className="font-mono text-xs font-semibold text-[#f5f2f0]">{title}</span>
        </div>

        <div className="flex flex-wrap items-center gap-2">
          <span className="inline-flex items-center gap-1 rounded border border-[#10b981]/45 bg-[#10b981]/15 px-2 py-0.5 font-mono text-[10px] font-bold text-[#34d399]">
            <ShieldCheck className="h-3 w-3" aria-hidden="true" />
            <span>
              {stats.classicalCount} Classical.choice · {stats.sorryCount} sorry · {stats.total} Theorems
            </span>
          </span>
          <button
            type="button"
            onClick={() => void handleCopy()}
            className="inline-flex items-center gap-1 rounded border border-[#94a3b8]/30 bg-[#12121a] px-2.5 py-1 font-mono text-[11px] font-medium text-[#f5f2f0] hover:border-[#ff4d6d]/60"
          >
            {copied ? (
              <>
                <Check className="h-3 w-3 text-[#34d399]" aria-hidden="true" />
                <span>Copied</span>
              </>
            ) : (
              <>
                <Copy className="h-3 w-3" aria-hidden="true" />
                <span>Copy Verbatim</span>
              </>
            )}
          </button>
        </div>
      </div>

      {/* Filter Pills */}
      <div className="flex flex-wrap items-center gap-1.5 border-b border-[#94a3b8]/15 bg-[#050507]/70 px-4 py-2 font-mono text-[11px]">
        {(
          [
            { id: "all", label: `All (${stats.total})` },
            { id: "zero", label: `0-Axiom Pure Kernel (${stats.zeroAxiom})` },
            { id: "propext", label: `[propext, Quot.sound] (${stats.total - stats.zeroAxiom})` },
            { id: "palomar", label: "Palomar / NonVacuity / Adversarial" },
          ] as const
        ).map((tab) => (
          <button
            key={tab.id}
            type="button"
            onClick={() => setFilter(tab.id)}
            aria-pressed={filter === tab.id}
            className={`rounded px-2.5 py-1 transition-colors ${
              filter === tab.id
                ? "bg-[#dc143c] font-semibold text-[#ffffff]"
                : "border border-[#94a3b8]/20 bg-[#12121a] text-[#94a3b8] hover:text-[#f5f2f0]"
            }`}
          >
            {tab.label}
          </button>
        ))}
      </div>

      {/* Code Block */}
      <div className="max-h-[420px] overflow-auto bg-[#050507] p-4 font-mono text-[11px] leading-6">
        {filteredLines.map((line, idx) => {
          const isZero = line.includes("does not depend on any axioms");
          const match = /^'([^']+)'\s+(.*)$/.exec(line);
          const symbol = match?.[1] ?? line;
          const tail = match?.[2] ?? "";

          return (
            <div key={`${symbol}-${idx}`} className="flex gap-3 whitespace-nowrap">
              <span className="font-mono-tabular w-7 shrink-0 select-none text-right text-[#94a3b8]">
                {String(idx + 1).padStart(2, "0")}
              </span>
              <span>
                <span className="text-[#f5f2f0]">&apos;{symbol}&apos;</span>{" "}
                <span className={isZero ? "text-[#34d399]" : "text-[#ff4d6d]"}>{tail}</span>
              </span>
            </div>
          );
        })}
      </div>
    </div>
  );
}
