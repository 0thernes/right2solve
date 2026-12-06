// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import * as echarts from "echarts";
import { useEffect, useMemo, useRef } from "react";
import type { ScorecardDataset } from "@/lib/schemas";

interface PrefixReviewRow {
  readonly prefix: string;
  readonly total: number;
  readonly confirmed: number;
  readonly known: number;
  readonly flagged: number;
}

interface OutcomeBucket {
  readonly count: number;
  readonly points: number;
}

interface ParsedLedger {
  readonly totalPoints: number;
  readonly outcomes: {
    readonly pending: OutcomeBucket;
    readonly known: OutcomeBucket;
    readonly misstated: OutcomeBucket;
    readonly step: OutcomeBucket;
    readonly warmup: OutcomeBucket;
    readonly open: OutcomeBucket;
  };
  readonly prefixes: readonly PrefixReviewRow[];
}

const DEFAULT_LEDGER: ParsedLedger = {
  totalPoints: 954140,
  outcomes: {
    pending: { count: 8258, points: 371102 },
    known: { count: 7862, points: 284812 },
    misstated: { count: 1918, points: 93682 },
    step: { count: 14745, points: 82100 },
    warmup: { count: 82, points: 193 },
    open: { count: 2693, points: 122251 },
  },
  prefixes: [
    { prefix: "oeis-*", total: 6212, confirmed: 2354, known: 2998, flagged: 860 },
    { prefix: "mo-*", total: 1987, confirmed: 253, known: 766, flagged: 968 },
    { prefix: "arxiv-*", total: 507, confirmed: 28, known: 338, flagged: 141 },
    { prefix: "mse-*", total: 175, confirmed: 18, known: 64, flagged: 93 },
    { prefix: "Erdos*", total: 145, confirmed: 11, known: 113, flagged: 21 },
    { prefix: "opg-*", total: 97, confirmed: 9, known: 68, flagged: 20 },
    { prefix: "wp-*", total: 56, confirmed: 0, known: 20, flagged: 36 },
    { prefix: "erdos-*", total: 48, confirmed: 0, known: 39, flagged: 9 },
  ],
};

function parseBucket(obj: unknown, fallback: OutcomeBucket): OutcomeBucket {
  if (!obj || typeof obj !== "object") return fallback;
  const rec = obj as Record<string, unknown>;
  return {
    count: typeof rec.count === "number" ? rec.count : fallback.count,
    points: typeof rec.points === "number" ? rec.points : fallback.points,
  };
}

function parseLedger(raw?: ScorecardDataset["lts_ledger"]): ParsedLedger {
  if (!raw || typeof raw !== "object") return DEFAULT_LEDGER;
  const totalPoints =
    typeof raw.total_points === "number" ? raw.total_points : DEFAULT_LEDGER.totalPoints;
  const outcomesRaw =
    raw.outcomes && typeof raw.outcomes === "object"
      ? (raw.outcomes as Record<string, unknown>)
      : {};

  const rawPrefixes = Array.isArray(raw.open_review_by_prefix) ? raw.open_review_by_prefix : [];
  const parsedPrefixes: PrefixReviewRow[] = rawPrefixes
    .filter((item): item is Record<string, unknown> => Boolean(item && typeof item === "object"))
    .map((item) => ({
      prefix: typeof item.prefix === "string" ? item.prefix : "other",
      total: typeof item.total === "number" ? item.total : 0,
      confirmed: typeof item.confirmed === "number" ? item.confirmed : 0,
      known: typeof item.known === "number" ? item.known : 0,
      flagged: typeof item.flagged === "number" ? item.flagged : 0,
    }))
    .filter((p) => p.total >= 45);

  return {
    totalPoints,
    outcomes: {
      pending: parseBucket(outcomesRaw.pending, DEFAULT_LEDGER.outcomes.pending),
      known: parseBucket(outcomesRaw.known, DEFAULT_LEDGER.outcomes.known),
      misstated: parseBucket(outcomesRaw.misstated, DEFAULT_LEDGER.outcomes.misstated),
      step: parseBucket(outcomesRaw.step, DEFAULT_LEDGER.outcomes.step),
      warmup: parseBucket(outcomesRaw.warmup, DEFAULT_LEDGER.outcomes.warmup),
      open: parseBucket(outcomesRaw.open, DEFAULT_LEDGER.outcomes.open),
    },
    prefixes: parsedPrefixes.length > 0 ? parsedPrefixes : DEFAULT_LEDGER.prefixes,
  };
}

export interface PointInflationWaterfallProps {
  readonly ltsLedger?: ScorecardDataset["lts_ledger"] | undefined;
  readonly className?: string | undefined;
}

export function PointInflationWaterfall({
  ltsLedger,
  className = "",
}: PointInflationWaterfallProps) {
  const parsed = useMemo(() => parseLedger(ltsLedger), [ltsLedger]);
  const waterfallRef = useRef<HTMLDivElement>(null);
  const prefixRef = useRef<HTMLDivElement>(null);

  useEffect(() => {
    const wfEl = waterfallRef.current;
    const pfEl = prefixRef.current;
    if (!wfEl || !pfEl) return;

    const wfChart = echarts.init(wfEl, undefined, { renderer: "canvas" });
    const pfChart = echarts.init(pfEl, undefined, { renderer: "canvas" });

    const { totalPoints, outcomes } = parsed;
    const stepAndWarmupPoints = outcomes.step.points + outcomes.warmup.points;
    const stepAndWarmupCount = outcomes.step.count + outcomes.warmup.count;
    const afterPending = totalPoints - outcomes.pending.points;
    const afterKnown = afterPending - outcomes.known.points;
    const afterMisstated = afterKnown - outcomes.misstated.points;
    const afterStepAndWarmup = afterMisstated - stepAndWarmupPoints;

    const waterfallMeta = [
      { label: "Official Awarded Total", pts: totalPoints, count: null as number | null },
      { label: "Pending Backlog (Unreviewed)", pts: outcomes.pending.points, count: outcomes.pending.count },
      { label: "Already Known (Duplicate)", pts: outcomes.known.points, count: outcomes.known.count },
      { label: "Misstated / Bogus Proofs", pts: outcomes.misstated.points, count: outcomes.misstated.count },
      { label: "Partial Step Leaves + Warmup", pts: stepAndWarmupPoints, count: stepAndWarmupCount },
      { label: "Confirmed Open Core", pts: outcomes.open.points, count: outcomes.open.count },
    ] as const;

    wfChart.setOption({
      animationDuration: 320,
      backgroundColor: "transparent",
      tooltip: {
        trigger: "axis",
        axisPointer: { type: "shadow" },
        backgroundColor: "#0b0b10",
        borderColor: "rgba(255,77,109,0.45)",
        textStyle: { color: "#f5f2f0", fontFamily: "JetBrains Mono, monospace", fontSize: 11 },
        formatter: (params: unknown) => {
          const list = Array.isArray(params) ? params : [params];
          const pointsEntry = list.find(
            (item) =>
              Boolean(item && typeof item === "object") &&
              (item as { seriesName?: string }).seriesName === "Points",
          ) as { dataIndex?: number } | undefined;
          const idx = typeof pointsEntry?.dataIndex === "number" ? pointsEntry.dataIndex : -1;
          const row = waterfallMeta[idx];
          if (!row) return "";
          const pct = totalPoints > 0 ? ((row.pts / totalPoints) * 100).toFixed(2) : "0.00";
          const countLine =
            row.count !== null
              ? `<div style="color:#94a3b8">Proofs: ${row.count.toLocaleString("en-US")}</div>`
              : "";
          return [
            `<div style="font-weight:700;color:#ff4d6d;margin-bottom:3px">${row.label}</div>`,
            `<div>Points: <b>${row.pts.toLocaleString("en-US")}</b> (${pct}%)</div>`,
            countLine,
          ].join("");
        },
      },
      grid: { left: 66, right: 16, top: 26, bottom: 52 },
      xAxis: {
        type: "category",
        data: [
          "Official\nTotal",
          "-Pending\n(38.9%)",
          "-Known\n(29.9%)",
          "-Misstated\n(9.8%)",
          "-Steps+Warm\n(8.6%)",
          "Confirmed\nOpen",
        ],
        axisLabel: { color: "#cbd5e1", fontFamily: "JetBrains Mono, monospace", fontSize: 9.5, interval: 0 },
        axisLine: { lineStyle: { color: "rgba(148,163,184,0.22)" } },
      },
      yAxis: {
        type: "value",
        max: 1000000,
        axisLabel: {
          color: "#94a3b8",
          fontFamily: "JetBrains Mono, monospace",
          fontSize: 10,
          formatter: (v: number) => `${Math.round(v / 1000)}k`,
        },
        splitLine: { lineStyle: { color: "rgba(148,163,184,0.12)" } },
      },
      series: [
        {
          name: "Base",
          type: "bar",
          stack: "wf",
          silent: true,
          tooltip: { show: false },
          itemStyle: { color: "transparent" },
          emphasis: { itemStyle: { color: "transparent" } },
          data: [0, afterPending, afterKnown, afterMisstated, afterStepAndWarmup, 0],
        },
        {
          name: "Points",
          type: "bar",
          stack: "wf",
          barMaxWidth: 40,
          data: [
            { value: totalPoints, itemStyle: { color: "#94a3b8", borderRadius: [3, 3, 0, 0] } },
            { value: outcomes.pending.points, itemStyle: { color: "#f59e0b" } },
            { value: outcomes.known.points, itemStyle: { color: "#64748b" } },
            { value: outcomes.misstated.points, itemStyle: { color: "#ff1e38" } },
            { value: stepAndWarmupPoints, itemStyle: { color: "#475569" } },
            { value: outcomes.open.points, itemStyle: { color: "#10b981", borderRadius: [3, 3, 0, 0] } },
          ],
          label: {
            show: true,
            position: "top",
            color: "#f5f2f0",
            fontFamily: "JetBrains Mono, monospace",
            fontSize: 9.5,
            formatter: (p: { value?: unknown }) =>
              typeof p.value === "number" ? `${(p.value / 1000).toFixed(1)}k` : "",
          },
        },
      ],
    });

    const orderedPrefixes = [...parsed.prefixes].reverse();
    pfChart.setOption({
      animationDuration: 320,
      backgroundColor: "transparent",
      tooltip: {
        trigger: "axis",
        axisPointer: { type: "shadow" },
        backgroundColor: "#0b0b10",
        borderColor: "rgba(255,77,109,0.45)",
        textStyle: { color: "#f5f2f0", fontFamily: "JetBrains Mono, monospace", fontSize: 11 },
      },
      legend: {
        top: 0,
        textStyle: { color: "#cbd5e1", fontFamily: "JetBrains Mono, monospace", fontSize: 10 },
      },
      grid: { left: 72, right: 20, top: 34, bottom: 26 },
      xAxis: {
        type: "value",
        max: 100,
        axisLabel: {
          color: "#94a3b8",
          fontFamily: "JetBrains Mono, monospace",
          fontSize: 10,
          formatter: "{value}%",
        },
        splitLine: { lineStyle: { color: "rgba(148,163,184,0.12)" } },
      },
      yAxis: {
        type: "category",
        data: orderedPrefixes.map((p) => p.prefix),
        axisLabel: { color: "#f5f2f0", fontFamily: "JetBrains Mono, monospace", fontSize: 10.5 },
        axisLine: { lineStyle: { color: "rgba(148,163,184,0.22)" } },
      },
      series: [
        {
          name: "Confirmed (%)",
          type: "bar",
          stack: "pct",
          itemStyle: { color: "#10b981" },
          data: orderedPrefixes.map((p) =>
            p.total > 0 ? Number(((p.confirmed / p.total) * 100).toFixed(1)) : 0,
          ),
        },
        {
          name: "Already Known (%)",
          type: "bar",
          stack: "pct",
          itemStyle: { color: "#64748b" },
          data: orderedPrefixes.map((p) =>
            p.total > 0 ? Number(((p.known / p.total) * 100).toFixed(1)) : 0,
          ),
        },
        {
          name: "Flagged Bogus (%)",
          type: "bar",
          stack: "pct",
          itemStyle: { color: "#ff1e38" },
          data: orderedPrefixes.map((p) =>
            p.total > 0 ? Number(((p.flagged / p.total) * 100).toFixed(1)) : 0,
          ),
        },
      ],
    });

    const observer = new ResizeObserver(() => {
      wfChart.resize();
      pfChart.resize();
    });
    observer.observe(wfEl);
    observer.observe(pfEl);

    return () => {
      observer.disconnect();
      wfChart.dispose();
      pfChart.dispose();
    };
  }, [parsed]);

  return (
    <div className={`grid gap-5 lg:grid-cols-2 ${className}`}>
      {/* Waterfall Card */}
      <div className="hud-panel rounded-lg p-4">
        <div className="mb-3 flex flex-wrap items-baseline justify-between gap-2">
          <div>
            <h3 className="font-mono text-xs font-semibold uppercase tracking-[0.14em] text-[#ff4d6d]">
              Point Inflation Waterfall (87.2% Noise)
            </h3>
            <p className="mt-0.5 text-xs text-[#94a3b8]">
              954,140 awarded points collapse to 122,251 confirmed open points once pending, known,
              misstated, step leaves, and warmup points are stripped.
            </p>
          </div>
          <span className="font-mono-tabular rounded border border-[#ff4d6d]/40 bg-[#7f0019]/35 px-2 py-0.5 font-mono text-[10px] font-bold text-[#ff4d6d]">
            12.81% SIGNAL
          </span>
        </div>
        <div
          ref={waterfallRef}
          className="h-[300px] w-full"
          role="img"
          aria-label="Waterfall chart showing 954,140 official LTS points collapsing to 122,251 confirmed open points"
        />
      </div>

      {/* Prefix Defect Breakdown */}
      <div className="hud-panel rounded-lg p-4">
        <div className="mb-3 flex flex-wrap items-baseline justify-between gap-2">
          <div>
            <h3 className="font-mono text-xs font-semibold uppercase tracking-[0.14em] text-[#ff4d6d]">
              open_review.json Prefix Defect Rates (N = 9,366)
            </h3>
            <p className="mt-0.5 text-xs text-[#94a3b8]">
              arXiv targets fail 94.5% (28/507 confirmed); Wikipedia wp-* targets fail 100.0%
              (0/56 confirmed); 87.8% of confirmed solves are OEIS sequences.
            </p>
          </div>
          <span className="font-mono-tabular rounded border border-[#f59e0b]/40 bg-[#f59e0b]/12 px-2 py-0.5 font-mono text-[10px] font-bold text-[#fbbf24]">
            94.5% ARXIV · 100% WP FAIL
          </span>
        </div>
        <div
          ref={prefixRef}
          className="h-[300px] w-full"
          role="img"
          aria-label="Stacked percentage bar chart of open_review.json confirmed, already-known, and flagged rates by target prefix"
        />
      </div>
    </div>
  );
}
