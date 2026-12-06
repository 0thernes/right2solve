// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import * as echarts from "echarts";
import { Flame, Skull, TrendingDown } from "lucide-react";
import { useEffect, useRef } from "react";

export interface DailyVelocityPoint {
  readonly date: string;
  readonly count: number;
}

const DEFAULT_VELOCITY: readonly DailyVelocityPoint[] = [
  { date: "2026-11-26", count: 529 },
  { date: "2026-11-27", count: 3249 },
  { date: "2026-11-28", count: 10481 },
  { date: "2026-11-29", count: 10460 },
  { date: "2026-11-30", count: 4028 },
  { date: "2026-12-01", count: 1779 },
  { date: "2026-12-02", count: 1613 },
  { date: "2026-12-03", count: 894 },
  { date: "2026-12-04", count: 2525 },
];

export interface DailyVelocityChartProps {
  readonly dailyVelocity?: readonly DailyVelocityPoint[] | undefined;
  readonly handedBackTotal?: number | undefined;
  readonly totalProofs?: number | undefined;
  readonly className?: string | undefined;
}

export function DailyVelocityChart({
  dailyVelocity = DEFAULT_VELOCITY,
  handedBackTotal = 380884,
  totalProofs = 35558,
  className = "",
}: DailyVelocityChartProps) {
  const containerRef = useRef<HTMLDivElement>(null);

  useEffect(() => {
    const el = containerRef.current;
    if (!el) return;
    const chart = echarts.init(el, undefined, { renderer: "canvas" });

    chart.setOption({
      animationDuration: 340,
      backgroundColor: "transparent",
      tooltip: {
        trigger: "axis",
        backgroundColor: "#0b0b10",
        borderColor: "rgba(255,77,109,0.45)",
        textStyle: { color: "#f5f2f0", fontFamily: "JetBrains Mono, monospace", fontSize: 11 },
      },
      grid: { left: 56, right: 20, top: 28, bottom: 32 },
      xAxis: {
        type: "category",
        data: dailyVelocity.map((d) => d.date.slice(5)),
        axisLabel: { color: "#cbd5e1", fontFamily: "JetBrains Mono, monospace", fontSize: 10.5 },
        axisLine: { lineStyle: { color: "rgba(148,163,184,0.22)" } },
      },
      yAxis: {
        type: "value",
        axisLabel: {
          color: "#94a3b8",
          fontFamily: "JetBrains Mono, monospace",
          fontSize: 10,
          formatter: (v: number) => (v >= 1000 ? `${(v / 1000).toFixed(0)}k` : String(v)),
        },
        splitLine: { lineStyle: { color: "rgba(148,163,184,0.12)" } },
      },
      series: [
        {
          name: "Merged PRs / Day",
          type: "line",
          smooth: 0.25,
          symbol: "circle",
          symbolSize: 8,
          lineStyle: { color: "#ff1e38", width: 2.5 },
          itemStyle: { color: "#ff4d6d", borderColor: "#f5f2f0", borderWidth: 1.5 },
          areaStyle: {
            color: new echarts.graphic.LinearGradient(0, 0, 0, 1, [
              { offset: 0, color: "rgba(255, 30, 56, 0.36)" },
              { offset: 1, color: "rgba(127, 0, 25, 0.02)" },
            ]),
          },
          label: {
            show: true,
            position: "top",
            color: "#f5f2f0",
            fontFamily: "JetBrains Mono, monospace",
            fontSize: 9.5,
            formatter: (p: { value?: unknown }) =>
              typeof p.value === "number" ? p.value.toLocaleString("en-US") : "",
          },
          data: dailyVelocity.map((d) => d.count),
        },
      ],
    });

    const observer = new ResizeObserver(() => chart.resize());
    observer.observe(el);
    return () => {
      observer.disconnect();
      chart.dispose();
    };
  }, [dailyVelocity]);

  return (
    <div className={`hud-panel rounded-lg p-4 ${className}`}>
      <div className="mb-4 flex flex-col justify-between gap-3 sm:flex-row sm:items-center">
        <div>
          <h3 className="font-mono text-xs font-semibold uppercase tracking-[0.14em] text-[#ff4d6d]">
            Nov 26 – Dec 4 Daily Velocity Collapse &amp; Graveyard Churn
          </h3>
          <p className="mt-0.5 text-xs text-[#94a3b8]">
            Daily merged volume fell 91.5% from the Nov 28 peak (10,481) to Dec 3 (894) as GitHub
            merge-ref collapse and review starvation compounded.
          </p>
        </div>
      </div>

      <div className="mb-4 grid grid-cols-1 gap-3 sm:grid-cols-3">
        <div className="rounded border border-[#ff4d6d]/35 bg-[#0b0b10] p-3">
          <div className="flex items-center gap-1.5 font-mono text-[10px] uppercase tracking-wider text-[#ff4d6d]">
            <TrendingDown className="h-3.5 w-3.5" aria-hidden="true" />
            <span>Peak-to-Trough Collapse</span>
          </div>
          <p className="font-mono-tabular mt-1 text-lg font-bold text-[#f5f2f0]">
            10,481 → 894
          </p>
          <p className="font-mono text-[10px] text-[#94a3b8]">-91.5% (Nov 28 → Dec 3)</p>
        </div>

        <div className="rounded border border-[#f59e0b]/35 bg-[#0b0b10] p-3">
          <div className="flex items-center gap-1.5 font-mono text-[10px] uppercase tracking-wider text-[#fbbf24]">
            <Skull className="h-3.5 w-3.5" aria-hidden="true" />
            <span>Graveyard Handed-Back Attempts</span>
          </div>
          <p className="font-mono-tabular mt-1 text-lg font-bold text-[#f5f2f0]">
            {handedBackTotal.toLocaleString("en-US")}
          </p>
          <p className="font-mono text-[10px] text-[#94a3b8]">
            Failed compute loop (10.7× all merged PRs)
          </p>
        </div>

        <div className="rounded border border-[#94a3b8]/25 bg-[#0b0b10] p-3">
          <div className="flex items-center gap-1.5 font-mono text-[10px] uppercase tracking-wider text-[#94a3b8]">
            <Flame className="h-3.5 w-3.5 text-[#ff4d6d]" aria-hidden="true" />
            <span>9-Day Conservation Total</span>
          </div>
          <p className="font-mono-tabular mt-1 text-lg font-bold text-[#f5f2f0]">
            {totalProofs.toLocaleString("en-US")}
          </p>
          <p className="font-mono text-[10px] text-[#94a3b8]">
            Verified by Lean lts_daily_velocity_conservation
          </p>
        </div>
      </div>

      <div
        ref={containerRef}
        className="h-[270px] w-full"
        role="img"
        aria-label="Daily merged PR velocity chart from Nov 26 to Dec 4 showing peak of 10,481 dropping to 894"
      />
    </div>
  );
}
