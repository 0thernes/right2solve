// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import * as echarts from "echarts";
import { AlertTriangle, Award, RotateCcw, ShieldCheck } from "lucide-react";
import { useEffect, useMemo, useRef, useState } from "react";
import { useVoice } from "@/components/hud/VoiceContext";
import {
  normalizeWeights,
  rankEntities,
  STANDARD_WEIGHTS,
  type EntityMetrics,
  type WeightVector,
} from "@/lib/scoring";

function escapeHtml(raw: string): string {
  return raw
    .replaceAll("&", "&amp;")
    .replaceAll("<", "&lt;")
    .replaceAll(">", "&gt;")
    .replaceAll('"', "&quot;")
    .replaceAll("'", "&#39;");
}

interface PresetSpec {
  readonly id: string;
  readonly label: string;
  readonly shortTag: string;
  readonly weights: WeightVector;
  readonly tone: "crimson" | "emerald" | "amber";
}

const ORMEC_PRESETS: readonly PresetSpec[] = [
  {
    id: "standard",
    label: "Standard 30/30/25/15",
    shortTag: "Default",
    weights: { wA: 30, wF: 30, wR: 25, wC: 15 },
    tone: "crimson",
  },
  {
    id: "max_speed_stress",
    label: "Max Speed Stress 17/17/16/50",
    shortTag: "wC = 50% Edge",
    weights: { wA: 17, wF: 17, wR: 16, wC: 50 },
    tone: "emerald",
  },
  {
    id: "pure_formal",
    label: "Pure Formal 25/60/15/0",
    shortTag: "Zero-Throughput",
    weights: { wA: 25, wF: 60, wR: 15, wC: 0 },
    tone: "emerald",
  },
  {
    id: "pure_raw_speed",
    label: "Pure Raw Speed 0/0/0/100 (Honest Loss)",
    shortTag: "LTS Wins",
    weights: { wA: 0, wF: 0, wR: 0, wC: 100 },
    tone: "amber",
  },
];

const SLIDER_META: ReadonlyArray<{
  readonly key: keyof WeightVector;
  readonly label: string;
  readonly fullName: string;
  readonly color: string;
}> = [
  { key: "wA", label: "ASOI", fullName: "Archival Scholarly Output & Fidelity", color: "#ff1e38" },
  { key: "wF", label: "FVTAI", fullName: "Formal Verification & TCB Assurance", color: "#ff4d6d" },
  { key: "wR", label: "RSEI", fullName: "Reproducibility & Supply Chain", color: "#34d399" },
  { key: "wC", label: "RCTI", fullName: "Raw Catalog Throughput", color: "#f59e0b" },
];

function apportionLinkedWeights(
  current: WeightVector,
  changedKey: keyof WeightVector,
  rawTarget: number,
): WeightVector {
  const clamped = Math.max(0, Math.min(100, Math.round(rawTarget)));
  const remaining = 100 - clamped;
  const allKeys: ReadonlyArray<keyof WeightVector> = ["wA", "wF", "wR", "wC"];
  const others = allKeys.filter((k) => k !== changedKey);

  if (remaining === 0) {
    return normalizeWeights({
      wA: changedKey === "wA" ? 100 : 0,
      wF: changedKey === "wF" ? 100 : 0,
      wR: changedKey === "wR" ? 100 : 0,
      wC: changedKey === "wC" ? 100 : 0,
    });
  }

  const otherSum = others.reduce((acc, k) => acc + current[k], 0);
  const next: Record<keyof WeightVector, number> = {
    wA: current.wA,
    wF: current.wF,
    wR: current.wR,
    wC: current.wC,
  };
  next[changedKey] = clamped;

  if (otherSum <= 0) {
    const base = Math.floor(remaining / 3);
    const rem = remaining % 3;
    others.forEach((k, idx) => {
      next[k] = base + (idx < rem ? 1 : 0);
    });
    return normalizeWeights(next);
  }

  const floors = others.map((k) => Math.floor((current[k] * remaining) / otherSum));
  const remainders = others.map((k, idx) => ({
    idx,
    rem: (current[k] * remaining) % otherSum,
  }));
  const deficit = remaining - floors.reduce((a, b) => a + b, 0);
  remainders.sort((a, b) => (b.rem !== a.rem ? b.rem - a.rem : a.idx - b.idx));
  for (let i = 0; i < deficit && i < remainders.length; i += 1) {
    const target = remainders[i];
    if (target) {
      floors[target.idx] = (floors[target.idx] ?? 0) + 1;
    }
  }
  others.forEach((k, idx) => {
    next[k] = floors[idx] ?? 0;
  });

  return normalizeWeights(next);
}

export interface OrmecSimulatorProps {
  readonly entities: readonly EntityMetrics[];
  readonly initialWeights?: WeightVector | undefined;
  readonly className?: string | undefined;
}

export function OrmecSimulator({
  entities,
  initialWeights = STANDARD_WEIGHTS,
  className = "",
}: OrmecSimulatorProps) {
  const { copy } = useVoice();
  const [weights, setWeights] = useState<WeightVector>(() => normalizeWeights(initialWeights));
  const [selectedOpponentId, setSelectedOpponentId] = useState<string>("marcusbuffett");

  const barContainerRef = useRef<HTMLDivElement>(null);
  const radarContainerRef = useRef<HTMLDivElement>(null);
  const barChartRef = useRef<echarts.ECharts | null>(null);
  const radarChartRef = useRef<echarts.ECharts | null>(null);

  const ranked = useMemo(() => rankEntities(entities, weights), [entities, weights]);
  const othernesRow = useMemo(
    () => ranked.find((r) => r.entity_id === "othernes") ?? ranked[0],
    [ranked],
  );
  const ltsOpponents = useMemo(
    () => ranked.filter((r) => r.entity_id !== "othernes"),
    [ranked],
  );
  const activeOpponent = useMemo(
    () =>
      ltsOpponents.find((r) => r.entity_id === selectedOpponentId) ??
      ltsOpponents[0] ??
      ranked[1],
    [ltsOpponents, ranked, selectedOpponentId],
  );

  const topLts = ltsOpponents[0];
  const isDominanceProved = weights.wC <= 50;
  const leader = ranked[0];

  // Initialize ECharts instances cleanly with ResizeObserver + dispose
  useEffect(() => {
    const barEl = barContainerRef.current;
    const radarEl = radarContainerRef.current;
    if (!barEl || !radarEl) return;

    const barChart = echarts.init(barEl, undefined, { renderer: "canvas" });
    const radarChart = echarts.init(radarEl, undefined, { renderer: "canvas" });
    barChartRef.current = barChart;
    radarChartRef.current = radarChart;

    barChart.on("click", (params) => {
      const entityId = typeof params.name === "string" ? params.name : "";
      if (entityId && entityId !== "othernes") {
        setSelectedOpponentId(entityId);
      }
    });

    const observer = new ResizeObserver(() => {
      barChart.resize();
      radarChart.resize();
    });
    observer.observe(barEl);
    observer.observe(radarEl);

    return () => {
      observer.disconnect();
      barChart.dispose();
      radarChart.dispose();
      barChartRef.current = null;
      radarChartRef.current = null;
    };
  }, []);

  // Update Bar & Radar options reactively
  useEffect(() => {
    const barChart = barChartRef.current;
    const radarChart = radarChartRef.current;
    if (!barChart || !radarChart || ranked.length === 0) return;

    const orderedBottomUp = [...ranked].reverse();

    barChart.setOption({
      animationDuration: 260,
      backgroundColor: "transparent",
      tooltip: {
        trigger: "axis",
        axisPointer: { type: "shadow" },
        backgroundColor: "#0b0b10",
        borderColor: "rgba(255,77,109,0.45)",
        textStyle: { color: "#f5f2f0", fontFamily: "JetBrains Mono, monospace", fontSize: 11 },
        formatter: (params: unknown) => {
          const list = Array.isArray(params) ? params : [params];
          const first = list[0] as { dataIndex?: number } | undefined;
          const idx = typeof first?.dataIndex === "number" ? first.dataIndex : -1;
          const row = orderedBottomUp[idx];
          if (!row) return "";
          return [
            `<div style="font-weight:700;color:#ff4d6d;margin-bottom:4px">#${row.rank} ${escapeHtml(row.name)}</div>`,
            `<div>ORMEC: <b>${(row.ormec1000 / 1000).toFixed(2)}</b> <span style="color:#94a3b8">(${row.ormec1000.toLocaleString("en-US")} / 100,000)</span></div>`,
            `<div style="margin-top:4px;color:#cbd5e1">ASOI ${(row.asoi / 10).toFixed(1)} · FVTAI ${(row.fvtai / 10).toFixed(1)} · RSEI ${(row.rsei / 10).toFixed(1)} · RCTI ${(row.rcti / 10).toFixed(1)}</div>`,
          ].join("");
        },
      },
      grid: { left: 108, right: 54, top: 10, bottom: 26 },
      xAxis: {
        type: "value",
        min: 0,
        max: 100,
        axisLabel: { color: "#94a3b8", fontFamily: "JetBrains Mono, monospace", fontSize: 10 },
        splitLine: { lineStyle: { color: "rgba(148,163,184,0.12)" } },
      },
      yAxis: {
        type: "category",
        data: orderedBottomUp.map((r) => r.entity_id),
        axisLine: { lineStyle: { color: "rgba(148,163,184,0.22)" } },
        axisLabel: {
          color: "#cbd5e1",
          fontFamily: "JetBrains Mono, monospace",
          fontSize: 10.5,
        },
      },
      series: [
        {
          type: "bar",
          barMaxWidth: 16,
          data: orderedBottomUp.map((r) => {
            const isOthernes = r.entity_id === "othernes";
            const isSelected = r.entity_id === activeOpponent?.entity_id;
            return {
              value: Number((r.ormec1000 / 1000).toFixed(2)),
              itemStyle: {
                color: isOthernes
                  ? "#ff1e38"
                  : isSelected
                    ? "#38bdf8"
                    : "rgba(148, 163, 184, 0.42)",
                borderRadius: [0, 3, 3, 0],
              },
            };
          }),
          label: {
            show: true,
            position: "right",
            color: "#f5f2f0",
            fontFamily: "JetBrains Mono, monospace",
            fontSize: 10,
            formatter: (p: { value?: unknown }) =>
              typeof p.value === "number" ? p.value.toFixed(2) : "",
          },
        },
      ],
    });

    if (othernesRow && activeOpponent) {
      radarChart.setOption({
        animationDuration: 260,
        backgroundColor: "transparent",
        tooltip: {
          backgroundColor: "#0b0b10",
          borderColor: "rgba(255,77,109,0.45)",
          textStyle: { color: "#f5f2f0", fontFamily: "JetBrains Mono, monospace", fontSize: 11 },
        },
        legend: {
          bottom: 0,
          textStyle: { color: "#cbd5e1", fontFamily: "JetBrains Mono, monospace", fontSize: 11 },
        },
        radar: {
          center: ["50%", "46%"],
          radius: "65%",
          indicator: [
            { name: `ASOI (${weights.wA}%)`, max: 100 },
            { name: `FVTAI (${weights.wF}%)`, max: 100 },
            { name: `RSEI (${weights.wR}%)`, max: 100 },
            { name: `RCTI (${weights.wC}%)`, max: 100 },
          ],
          axisName: {
            color: "#f5f2f0",
            fontFamily: "JetBrains Mono, monospace",
            fontSize: 10.5,
          },
          splitArea: { areaStyle: { color: ["rgba(18,18,26,0.65)", "rgba(11,11,16,0.45)"] } },
          splitLine: { lineStyle: { color: "rgba(148,163,184,0.18)" } },
          axisLine: { lineStyle: { color: "rgba(148,163,184,0.22)" } },
        },
        series: [
          {
            type: "radar",
            data: [
              {
                name: "0thernes",
                value: [
                  othernesRow.asoi / 10,
                  othernesRow.fvtai / 10,
                  othernesRow.rsei / 10,
                  othernesRow.rcti / 10,
                ],
                lineStyle: { color: "#ff1e38", width: 2.2 },
                itemStyle: { color: "#ff1e38" },
                areaStyle: { color: "rgba(255, 30, 56, 0.24)" },
              },
              {
                name: activeOpponent.entity_id,
                value: [
                  activeOpponent.asoi / 10,
                  activeOpponent.fvtai / 10,
                  activeOpponent.rsei / 10,
                  activeOpponent.rcti / 10,
                ],
                lineStyle: { color: "#38bdf8", width: 2 },
                itemStyle: { color: "#38bdf8" },
                areaStyle: { color: "rgba(56, 189, 248, 0.16)" },
              },
            ],
          },
        ],
      });
    }
  }, [activeOpponent, othernesRow, ranked, weights]);

  const ratioLabel =
    othernesRow && topLts && topLts.ormec1000 > 0
      ? `${(othernesRow.ormec1000 / topLts.ormec1000).toFixed(2)}×`
      : "—";

  return (
    <div className={`space-y-5 ${className}`}>
      {/* Dynamic Lean 4.35.0 Certificate Banner */}
      <div
        role="status"
        className={`flex flex-col justify-between gap-3 rounded-lg border p-4 sm:flex-row sm:items-center ${
          isDominanceProved
            ? "border-[#10b981]/45 bg-[#10b981]/10"
            : "border-[#f59e0b]/45 bg-[#f59e0b]/12"
        }`}
      >
        <div className="flex items-start gap-3">
          {isDominanceProved ? (
            <ShieldCheck className="mt-0.5 h-5 w-5 shrink-0 text-[#34d399]" aria-hidden="true" />
          ) : (
            <AlertTriangle className="mt-0.5 h-5 w-5 shrink-0 text-[#fbbf24]" aria-hidden="true" />
          )}
          <div className="space-y-1">
            <p
              className={`font-mono text-xs font-bold tracking-wider ${
                isDominanceProved ? "text-[#34d399]" : "text-[#fbbf24]"
              }`}
            >
              {isDominanceProved
                ? "wC <= 50% -> KERNEL-PROVED 0THERNES DOMINANCE [propext, Quot.sound]"
                : "wC > 50% -> HONEST SPEED-DOMINATED REGIME (jleguina > 0thernes at wC=100)"}
            </p>
            <p className="text-xs text-[#cbd5e1]">
              {isDominanceProved
                ? `Lean 4.35.0 theorem othernes_dominates_simplex_le50 proves strict #1 dominance across all 154,751 integer weight vectors with wC <= 50 (0 Classical.choice).`
                : `Outside the proved wC <= 50% simplex region: AdversarialTests.not_simplex_dominance_at_wC_51 & jleguina_beats_othernes_at_pure_rcti document exact throughput crossover.`}
            </p>
          </div>
        </div>
        <div className="flex shrink-0 items-center gap-2 font-mono text-xs">
          <span className="rounded border border-[#94a3b8]/25 bg-[#0b0b10] px-2.5 py-1 text-[#f5f2f0]">
            Leader: <strong className="text-[#ff4d6d]">{leader?.entity_id ?? "—"}</strong>{" "}
            <span className="font-mono-tabular">
              ({((leader?.ormec1000 ?? 0) / 1000).toFixed(2)})
            </span>
          </span>
        </div>
      </div>

      {/* Presets & Sliders Panel */}
      <div className="grid gap-5 lg:grid-cols-12">
        <div className="hud-panel space-y-4 rounded-lg p-4 lg:col-span-5">
          <div className="flex items-center justify-between gap-2">
            <span className="font-mono text-xs font-semibold uppercase tracking-[0.14em] text-[#ff4d6d]">
              Simplex Weight Vector (Sum = {weights.wA + weights.wF + weights.wR + weights.wC}%)
            </span>
            <button
              type="button"
              onClick={() => setWeights({ ...STANDARD_WEIGHTS })}
              className="inline-flex items-center gap-1 rounded border border-[#94a3b8]/25 bg-[#12121a] px-2 py-1 font-mono text-[10px] text-[#f5f2f0] hover:border-[#ff4d6d]/60"
            >
              <RotateCcw className="h-3 w-3" aria-hidden="true" />
              <span>Reset</span>
            </button>
          </div>

          {/* 4 Quick Preset Buttons */}
          <div className="grid grid-cols-1 gap-2 sm:grid-cols-2">
            {ORMEC_PRESETS.map((preset) => {
              const isSelected =
                weights.wA === preset.weights.wA &&
                weights.wF === preset.weights.wF &&
                weights.wR === preset.weights.wR &&
                weights.wC === preset.weights.wC;
              return (
                <button
                  key={preset.id}
                  type="button"
                  onClick={() => setWeights(normalizeWeights(preset.weights))}
                  aria-pressed={isSelected}
                  className={`rounded border px-2.5 py-2 text-left font-mono text-[11px] transition-colors ${
                    isSelected
                      ? preset.tone === "amber"
                        ? "border-[#f59e0b]/70 bg-[#f59e0b]/20 text-[#f5f2f0]"
                        : "border-[#ff4d6d]/75 bg-[#7f0019]/45 text-[#f5f2f0]"
                      : "border-[#94a3b8]/20 bg-[#0b0b10] text-[#cbd5e1] hover:border-[#ff4d6d]/45"
                  }`}
                >
                  <div className="font-semibold leading-tight">{preset.label}</div>
                  <div className="mt-0.5 text-[10px] text-[#94a3b8]">{preset.shortTag}</div>
                </button>
              );
            })}
          </div>

          {/* 4 Linked Sliders */}
          <div className="space-y-3.5 pt-1">
            {SLIDER_META.map((s) => {
              const val = weights[s.key];
              return (
                <div key={s.key} className="space-y-1.5">
                  <div className="flex items-baseline justify-between gap-2">
                    <label
                      htmlFor={`ormec-slider-${s.key}`}
                      className="font-mono text-xs font-semibold text-[#f5f2f0]"
                    >
                      <span style={{ color: s.color }}>{s.label}</span>{" "}
                      <span className="font-normal text-[#94a3b8]">— {s.fullName}</span>
                    </label>
                    <span className="font-mono-tabular text-sm font-bold text-[#f5f2f0]">
                      {val}%
                    </span>
                  </div>
                  <input
                    id={`ormec-slider-${s.key}`}
                    type="range"
                    min={0}
                    max={100}
                    step={1}
                    value={val}
                    onChange={(ev) =>
                      setWeights((prev) =>
                        apportionLinkedWeights(prev, s.key, Number(ev.target.value)),
                      )
                    }
                    className="r2s-slider"
                    aria-valuemin={0}
                    aria-valuemax={100}
                    aria-valuenow={val}
                  />
                </div>
              );
            })}
          </div>

          {/* Compact Integer Parity Readout */}
          <div className="grid grid-cols-3 gap-2 border-t border-[#94a3b8]/15 pt-3 font-mono text-xs">
            <div className="rounded border border-[#94a3b8]/15 bg-[#0b0b10] p-2.5">
              <div className="text-[10px] text-[#94a3b8]">0thernes</div>
              <div className="font-mono-tabular mt-0.5 text-base font-bold text-[#ff4d6d]">
                {((othernesRow?.ormec1000 ?? 0) / 1000).toFixed(2)}
              </div>
              <div className="font-mono-tabular text-[10px] text-[#94a3b8]">
                Rank #{othernesRow?.rank ?? 1}
              </div>
            </div>
            <div className="rounded border border-[#94a3b8]/15 bg-[#0b0b10] p-2.5">
              <div className="text-[10px] text-[#94a3b8]">Top LTS</div>
              <div className="font-mono-tabular mt-0.5 text-base font-bold text-[#38bdf8]">
                {((topLts?.ormec1000 ?? 0) / 1000).toFixed(2)}
              </div>
              <div className="truncate text-[10px] text-[#94a3b8]">{topLts?.entity_id ?? "—"}</div>
            </div>
            <div className="rounded border border-[#94a3b8]/15 bg-[#0b0b10] p-2.5">
              <div className="text-[10px] text-[#94a3b8]">Ratio</div>
              <div className="font-mono-tabular mt-0.5 text-base font-bold text-[#f5f2f0]">
                {ratioLabel}
              </div>
              <div className="text-[10px] text-[#94a3b8]">Exact Int</div>
            </div>
          </div>

          <p className="font-mono text-[10px] leading-relaxed text-[#94a3b8]">
            {copy.ormecSimulator.formulaNote}
          </p>
        </div>

        {/* Live ECharts Visualizations */}
        <div className="grid gap-5 lg:col-span-7">
          {/* Horizontal Ranked Bar Chart */}
          <div className="hud-panel rounded-lg p-4">
            <div className="mb-2 flex flex-wrap items-center justify-between gap-2">
              <div className="flex items-center gap-2 font-mono text-xs font-semibold text-[#f5f2f0]">
                <Award className="h-4 w-4 text-[#ff4d6d]" aria-hidden="true" />
                <span>All 15 Entities — Exact ORMEC Standings (Click bar to inspect radar)</span>
              </div>
              <span className="font-mono-tabular text-[10px] text-[#94a3b8]">
                ORMEC_1000 / 1000
              </span>
            </div>
            <div
              ref={barContainerRef}
              className="h-[340px] w-full"
              role="img"
              aria-label="Horizontal bar chart of exact ORMEC scores across all 15 entities"
            />
          </div>

          {/* 4-Axis Radar Chart */}
          <div className="hud-panel rounded-lg p-4">
            <div className="mb-2 flex flex-wrap items-center justify-between gap-2">
              <span className="font-mono text-xs font-semibold text-[#f5f2f0]">
                4-Axis Sub-Index Profile: 0thernes vs Selected LTS Leader
              </span>
              <label className="flex items-center gap-2 font-mono text-[11px] text-[#94a3b8]">
                <span>Compare:</span>
                <select
                  value={activeOpponent?.entity_id ?? "marcusbuffett"}
                  onChange={(ev) => setSelectedOpponentId(ev.target.value)}
                  aria-label="Select LTS entity for 4-axis radar comparison"
                  className="rounded border border-[#94a3b8]/30 bg-[#0b0b10] px-2 py-1 font-mono text-xs text-[#f5f2f0]"
                >
                  {ltsOpponents.map((opp) => (
                    <option key={opp.entity_id} value={opp.entity_id}>
                      #{opp.rank} {opp.entity_id} ({(opp.ormec1000 / 1000).toFixed(2)})
                    </option>
                  ))}
                </select>
              </label>
            </div>
            <div
              ref={radarContainerRef}
              className="h-[260px] w-full"
              role="img"
              aria-label={`4-axis radar comparing 0thernes and ${activeOpponent?.entity_id ?? "LTS leader"} across ASOI, FVTAI, RSEI, and RCTI`}
            />
          </div>
        </div>
      </div>
    </div>
  );
}
