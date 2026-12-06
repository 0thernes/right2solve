// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import * as echarts from "echarts";
import { ArrowDownUp, ChevronLeft, ChevronRight, Search, Sparkles } from "lucide-react";
import { useEffect, useMemo, useRef, useState } from "react";
import { useVoice } from "@/components/hud/VoiceContext";
import type { SolverRecord, SolversResponse } from "@/lib/schemas";

type SolverSortField =
  | "rank"
  | "official_points"
  | "total_prs"
  | "confirmed_research"
  | "flagged_rate_bps";

function escapeHtml(raw: string): string {
  return raw
    .replaceAll("&", "&amp;")
    .replaceAll("<", "&lt;")
    .replaceAll(">", "&gt;")
    .replaceAll('"', "&quot;")
    .replaceAll("'", "&#39;");
}

function sanitizeSafeQuery(input: string): string {
  return input
    .replace(/[^A-Za-z0-9_#.: -]/g, "")
    .replace(/\.{2,}/g, ".")
    .slice(0, 64);
}

const CLEAN_RESEARCHERS = new Set(["tatashbar", "coracle-us"]);

export interface SolverScatterChartProps {
  readonly initialScatterRows?: readonly SolverRecord[] | undefined;
  readonly initialTablePage?: SolversResponse | undefined;
  readonly className?: string | undefined;
}

export function SolverScatterChart({
  initialScatterRows,
  initialTablePage,
  className = "",
}: SolverScatterChartProps) {
  const { copy } = useVoice();

  const [scatterRows, setScatterRows] = useState<readonly SolverRecord[]>(
    initialScatterRows ?? [],
  );
  const [scatterLoading, setScatterLoading] = useState(!initialScatterRows);

  const [page, setPage] = useState(initialTablePage?.page ?? 1);
  const [sort, setSort] = useState<SolverSortField>("rank");
  const [order, setOrder] = useState<"asc" | "desc">("asc");
  const [rawQuery, setRawQuery] = useState("");
  const [debouncedQuery, setDebouncedQuery] = useState("");
  const [tableData, setTableData] = useState<SolversResponse>(
    initialTablePage ?? {
      view: "table",
      total: 1237,
      page: 1,
      limit: 25,
      rows: [],
    },
  );
  const [tableLoading, setTableLoading] = useState(!initialTablePage);

  const scatterElRef = useRef<HTMLDivElement>(null);
  const scatterChartRef = useRef<echarts.ECharts | null>(null);
  const initialTablePageNum = initialTablePage?.page ?? 1;
  const skipInitialTableFetchRef = useRef(
    Boolean(initialTablePage && initialTablePage.rows.length > 0),
  );

  // Debounce search input cleanly; only reset page when sanitized query actually changes
  useEffect(() => {
    const nextQ = sanitizeSafeQuery(rawQuery.trim());
    if (nextQ === debouncedQuery) return;
    const timer = window.setTimeout(() => {
      setDebouncedQuery(nextQ);
      setPage(1);
      setTableLoading(true);
    }, 220);
    return () => window.clearTimeout(timer);
  }, [rawQuery, debouncedQuery]);

  // Fetch all 1,237 scatter points once if not pre-supplied via SSR props
  useEffect(() => {
    if (initialScatterRows && initialScatterRows.length > 0) return;
    const controller = new AbortController();
    fetch("/api/solvers?view=scatter", { signal: controller.signal })
      .then((res) => (res.ok ? (res.json() as Promise<SolversResponse>) : null))
      .then((json) => {
        if (!controller.signal.aborted && json && Array.isArray(json.rows)) {
          setScatterRows(json.rows);
        }
      })
      .catch(() => undefined)
      .finally(() => {
        if (!controller.signal.aborted) {
          setScatterLoading(false);
        }
      });
    return () => controller.abort();
  }, [initialScatterRows]);

  // Fetch paginated table slice from /api/solvers (skip initial mount when SSR page matches)
  useEffect(() => {
    if (
      skipInitialTableFetchRef.current &&
      page === initialTablePageNum &&
      sort === "rank" &&
      order === "asc" &&
      debouncedQuery === ""
    ) {
      skipInitialTableFetchRef.current = false;
      return;
    }
    skipInitialTableFetchRef.current = false;

    const controller = new AbortController();
    const params = new URLSearchParams({
      view: "table",
      page: String(page),
      limit: "25",
      sort,
      order,
    });
    if (debouncedQuery.length > 0) {
      params.set("q", debouncedQuery);
    }

    fetch(`/api/solvers?${params.toString()}`, { signal: controller.signal })
      .then((res) => (res.ok ? (res.json() as Promise<SolversResponse>) : null))
      .then((json) => {
        if (!controller.signal.aborted && json && Array.isArray(json.rows)) {
          setTableData(json);
        }
      })
      .catch(() => undefined)
      .finally(() => {
        if (!controller.signal.aborted) {
          setTableLoading(false);
        }
      });

    return () => controller.abort();
  }, [page, sort, order, debouncedQuery, initialTablePageNum]);

  // Partition scatter points into semantic cohorts
  const scatterSeries = useMemo(() => {
    const highDefectTop25: Array<{ value: [number, number, number]; row: SolverRecord }> = [];
    const top25Moderate: Array<{ value: [number, number, number]; row: SolverRecord }> = [];
    const cleanResearchers: Array<{ value: [number, number, number]; row: SolverRecord }> = [];
    const longTail: Array<{ value: [number, number, number]; row: SolverRecord }> = [];

    for (const row of scatterRows) {
      const xPts = Math.max(1, row.official_points);
      const yRes = row.confirmed_research;
      const flaggedPct = row.flagged_rate_bps / 100;
      const item = { value: [xPts, yRes, flaggedPct] as [number, number, number], row };

      if (
        CLEAN_RESEARCHERS.has(row.handle) ||
        (row.confirmed_research >= 1 && row.flagged_bogus === 0)
      ) {
        cleanResearchers.push(item);
      } else if (row.rank <= 25 && row.flagged_rate_bps >= 2000) {
        highDefectTop25.push(item);
      } else if (row.rank <= 25) {
        top25Moderate.push(item);
      } else {
        longTail.push(item);
      }
    }

    return { highDefectTop25, top25Moderate, cleanResearchers, longTail };
  }, [scatterRows]);

  // Initialize ECharts instance + ResizeObserver + cleanup
  useEffect(() => {
    const el = scatterElRef.current;
    if (!el) return;
    const chart = echarts.init(el, undefined, { renderer: "canvas" });
    scatterChartRef.current = chart;

    const observer = new ResizeObserver(() => chart.resize());
    observer.observe(el);
    return () => {
      observer.disconnect();
      chart.dispose();
      scatterChartRef.current = null;
    };
  }, []);

  // Update scatter chart options
  useEffect(() => {
    const chart = scatterChartRef.current;
    if (!chart) return;

    const symbolSize = (val: unknown) => {
      const arr = Array.isArray(val) ? val : [];
      const flagPct = typeof arr[2] === "number" ? arr[2] : 0;
      return Math.max(6, Math.min(26, 6 + flagPct * 0.2));
    };

    chart.setOption({
      animationDuration: 300,
      backgroundColor: "transparent",
      tooltip: {
        trigger: "item",
        backgroundColor: "#0b0b10",
        borderColor: "rgba(255,77,109,0.45)",
        textStyle: { color: "#f5f2f0", fontFamily: "JetBrains Mono, monospace", fontSize: 11 },
        formatter: (params: unknown) => {
          const p = params as { data?: { row?: SolverRecord } };
          const row = p.data?.row;
          if (!row) return "";
          const flagPct = (row.flagged_rate_bps / 100).toFixed(1);
          return [
            `<div style="font-weight:700;color:#ff4d6d;margin-bottom:4px">#${row.rank} ${escapeHtml(row.handle)}</div>`,
            `<div>Official Points: <b>${row.official_points.toLocaleString("en-US")}</b></div>`,
            `<div>Confirmed Research: <b style="color:#34d399">${row.confirmed_research}</b> · Confirmed Open: ${row.confirmed_open}</div>`,
            `<div>Total PRs: ${row.total_prs.toLocaleString("en-US")} · Pending: ${row.pending_prs.toLocaleString("en-US")}</div>`,
            `<div>Flagged Bogus: <b style="color:${row.flagged_bogus > 0 ? "#ff4d6d" : "#34d399"}">${row.flagged_bogus} (${flagPct}%)</b></div>`,
          ].join("");
        },
      },
      legend: {
        top: 0,
        textStyle: { color: "#cbd5e1", fontFamily: "JetBrains Mono, monospace", fontSize: 10.5 },
      },
      grid: { left: 56, right: 24, top: 44, bottom: 44 },
      xAxis: {
        type: "log",
        name: "Official LTS Points (Log Scale)",
        nameLocation: "middle",
        nameGap: 28,
        min: 1,
        nameTextStyle: { color: "#94a3b8", fontFamily: "JetBrains Mono, monospace", fontSize: 11 },
        axisLabel: { color: "#94a3b8", fontFamily: "JetBrains Mono, monospace", fontSize: 10 },
        splitLine: { lineStyle: { color: "rgba(148,163,184,0.12)" } },
      },
      yAxis: {
        type: "value",
        name: "Confirmed Research",
        min: 0,
        max: 5,
        interval: 1,
        nameTextStyle: { color: "#94a3b8", fontFamily: "JetBrains Mono, monospace", fontSize: 11 },
        axisLabel: { color: "#94a3b8", fontFamily: "JetBrains Mono, monospace", fontSize: 10 },
        splitLine: { lineStyle: { color: "rgba(148,163,184,0.12)" } },
      },
      series: [
        {
          name: "Long Tail (1,200+ Solvers)",
          type: "scatter",
          symbolSize: 5.5,
          itemStyle: { color: "rgba(148, 163, 184, 0.34)" },
          data: scatterSeries.longTail,
        },
        {
          name: "Top-25 (<20% Flagged)",
          type: "scatter",
          symbolSize,
          itemStyle: { color: "#f59e0b", borderColor: "#f5f2f0", borderWidth: 0.8 },
          data: scatterSeries.top25Moderate,
        },
        {
          name: "High-Defect Top-25 (>=20% Flagged)",
          type: "scatter",
          symbolSize,
          itemStyle: { color: "#ff1e38", borderColor: "#f5f2f0", borderWidth: 1 },
          data: scatterSeries.highDefectTop25,
        },
        {
          name: "0%-Defect Clean Researchers (tatashbar, coracle-us)",
          type: "scatter",
          symbolSize: 13,
          itemStyle: { color: "#10b981", borderColor: "#f5f2f0", borderWidth: 1.5 },
          data: scatterSeries.cleanResearchers,
        },
      ],
    });
  }, [scatterSeries]);

  const totalPages = Math.max(1, Math.ceil(tableData.total / Math.max(1, tableData.limit)));

  const handleSortToggle = (field: SolverSortField) => {
    setTableLoading(true);
    if (sort === field) {
      setOrder((prev) => (prev === "asc" ? "desc" : "asc"));
    } else {
      setSort(field);
      setOrder(field === "rank" ? "asc" : "desc");
    }
    setPage(1);
  };

  return (
    <div className={`space-y-5 ${className}`}>
      {/* Log-Scale Scatter Panel */}
      <div className="hud-panel rounded-lg p-4">
        <div className="mb-2 flex flex-wrap items-center justify-between gap-2">
          <div>
            <h3 className="font-mono text-xs font-semibold uppercase tracking-[0.14em] text-[#ff4d6d]">
              1,237-Solver Signal vs Official Points Map
            </h3>
            <p className="mt-0.5 text-xs text-[#94a3b8]">{copy.top25Xray.scatterCaption}</p>
          </div>
          <span className="font-mono-tabular rounded border border-[#94a3b8]/25 bg-[#0b0b10] px-2.5 py-1 font-mono text-[10px] text-[#cbd5e1]">
            {scatterLoading
              ? "Loading 1,237 solvers..."
              : `${scatterRows.length.toLocaleString("en-US")} solvers plotted · Bubble = Flagged %`}
          </span>
        </div>
        <div
          ref={scatterElRef}
          className="h-[340px] w-full sm:h-[380px]"
          role="img"
          aria-label="Log-scale scatter chart of official points vs confirmed research solves across all 1,237 solvers"
        />
      </div>

      {/* Paginated & Searchable Solvers Table */}
      <div className="hud-panel overflow-hidden rounded-lg">
        <div className="flex flex-col justify-between gap-3 border-b border-[#94a3b8]/15 bg-[#0b0b10] p-4 sm:flex-row sm:items-center">
          <div className="relative max-w-sm flex-1">
            <Search
              className="pointer-events-none absolute top-1/2 left-3 h-4 w-4 -translate-y-1/2 text-[#94a3b8]"
              aria-hidden="true"
            />
            <input
              type="search"
              value={rawQuery}
              onChange={(ev) => setRawQuery(ev.target.value)}
              placeholder="Search handle (e.g. tatashbar, Genbox, solver_#0042)..."
              aria-label="Search solver handles"
              className="w-full rounded border border-[#94a3b8]/30 bg-[#050507] py-1.5 pr-3 pl-9 font-mono text-xs text-[#f5f2f0] placeholder:text-[#94a3b8] focus:border-[#ff4d6d]"
            />
          </div>

          <div className="flex flex-wrap items-center gap-2 font-mono text-[11px] text-[#94a3b8]">
            <span className="font-mono-tabular">
              Showing{" "}
              <strong className="text-[#f5f2f0]">{tableData.rows.length}</strong> of{" "}
              <strong className="text-[#f5f2f0]">
                {tableData.total.toLocaleString("en-US")}
              </strong>
            </span>
            <div className="flex items-center gap-1">
              <button
                type="button"
                disabled={page <= 1 || tableLoading}
                onClick={() => {
                  setTableLoading(true);
                  setPage((p) => Math.max(1, p - 1));
                }}
                aria-label="Previous solvers page"
                className="inline-flex h-7 w-7 items-center justify-center rounded border border-[#94a3b8]/30 bg-[#12121a] text-[#f5f2f0] hover:border-[#ff4d6d]/60 disabled:opacity-40"
              >
                <ChevronLeft className="h-3.5 w-3.5" aria-hidden="true" />
              </button>
              <span className="font-mono-tabular px-2 text-[#f5f2f0]">
                {page} / {totalPages}
              </span>
              <button
                type="button"
                disabled={page >= totalPages || tableLoading}
                onClick={() => {
                  setTableLoading(true);
                  setPage((p) => Math.min(totalPages, p + 1));
                }}
                aria-label="Next solvers page"
                className="inline-flex h-7 w-7 items-center justify-center rounded border border-[#94a3b8]/30 bg-[#12121a] text-[#f5f2f0] hover:border-[#ff4d6d]/60 disabled:opacity-40"
              >
                <ChevronRight className="h-3.5 w-3.5" aria-hidden="true" />
              </button>
            </div>
          </div>
        </div>

        <div className="overflow-x-auto">
          <table className="w-full min-w-[680px] border-collapse text-left font-mono text-xs">
            <thead>
              <tr className="border-b border-[#94a3b8]/15 bg-[#0b0b10]/80 text-[10px] uppercase tracking-wider text-[#94a3b8]">
                {(
                  [
                    { field: "rank", label: "Rank" },
                    { field: null, label: "Handle" },
                    { field: "official_points", label: "Official Pts" },
                    { field: "total_prs", label: "Total PRs" },
                    { field: null, label: "Pending" },
                    { field: null, label: "Conf. Open" },
                    { field: "confirmed_research", label: "Conf. Research" },
                    { field: "flagged_rate_bps", label: "Flagged Rate" },
                  ] as const
                ).map((col) => (
                  <th key={col.label} className="px-3.5 py-2.5 font-semibold">
                    {col.field ? (
                      <button
                        type="button"
                        onClick={() => handleSortToggle(col.field)}
                        className={`inline-flex items-center gap-1 hover:text-[#f5f2f0] ${
                          sort === col.field ? "text-[#ff4d6d]" : ""
                        }`}
                      >
                        <span>{col.label}</span>
                        <ArrowDownUp className="h-3 w-3" aria-hidden="true" />
                      </button>
                    ) : (
                      col.label
                    )}
                  </th>
                ))}
              </tr>
            </thead>
            <tbody className="divide-y divide-[#94a3b8]/10">
              {tableLoading && tableData.rows.length === 0 ? (
                <tr>
                  <td colSpan={8} className="px-4 py-8 text-center text-[#94a3b8]">
                    Querying paginated /api/solvers ledger...
                  </td>
                </tr>
              ) : tableData.rows.length === 0 ? (
                <tr>
                  <td colSpan={8} className="px-4 py-8 text-center text-[#94a3b8]">
                    No solver handles matched &ldquo;{debouncedQuery}&rdquo;.
                  </td>
                </tr>
              ) : (
                tableData.rows.map((row) => {
                  const isClean = CLEAN_RESEARCHERS.has(row.handle);
                  const isHighDefect = row.flagged_rate_bps >= 2500;
                  const flagPct = (row.flagged_rate_bps / 100).toFixed(1);
                  return (
                    <tr
                      key={`${row.rank}-${row.handle}`}
                      className="transition-colors hover:bg-[#12121a]/80"
                    >
                      <td className="font-mono-tabular px-3.5 py-2.5 text-[#94a3b8]">
                        #{row.rank}
                      </td>
                      <td className="px-3.5 py-2.5">
                        <div className="flex items-center gap-2">
                          <span
                            className={`font-semibold ${
                              isClean
                                ? "text-[#34d399]"
                                : row.is_named
                                  ? "text-[#f5f2f0]"
                                  : "text-[#94a3b8]"
                            }`}
                          >
                            {row.handle}
                          </span>
                          {isClean ? (
                            <span className="inline-flex items-center gap-1 rounded border border-[#10b981]/45 bg-[#10b981]/15 px-1.5 py-0.5 text-[9px] font-bold text-[#34d399]">
                              <Sparkles className="h-2.5 w-2.5" aria-hidden="true" />
                              0% DEFECT
                            </span>
                          ) : null}
                        </div>
                      </td>
                      <td className="font-mono-tabular px-3.5 py-2.5 font-semibold text-[#f5f2f0]">
                        {row.official_points.toLocaleString("en-US")}
                      </td>
                      <td className="font-mono-tabular px-3.5 py-2.5 text-[#cbd5e1]">
                        {row.total_prs.toLocaleString("en-US")}
                      </td>
                      <td className="font-mono-tabular px-3.5 py-2.5 text-[#fbbf24]">
                        {row.pending_prs.toLocaleString("en-US")}
                      </td>
                      <td className="font-mono-tabular px-3.5 py-2.5 text-[#cbd5e1]">
                        {row.confirmed_open.toLocaleString("en-US")}
                      </td>
                      <td className="font-mono-tabular px-3.5 py-2.5">
                        <span
                          className={
                            row.confirmed_research > 0
                              ? "font-bold text-[#34d399]"
                              : "text-[#94a3b8]"
                          }
                        >
                          {row.confirmed_research}
                        </span>
                      </td>
                      <td className="font-mono-tabular px-3.5 py-2.5">
                        <span
                          className={`rounded px-1.5 py-0.5 font-semibold ${
                            isHighDefect
                              ? "bg-[#7f0019]/50 text-[#ff4d6d]"
                              : row.flagged_bogus === 0
                                ? "bg-[#10b981]/15 text-[#34d399]"
                                : "text-[#cbd5e1]"
                          }`}
                        >
                          {flagPct}% ({row.flagged_bogus})
                        </span>
                      </td>
                    </tr>
                  );
                })
              )}
            </tbody>
          </table>
        </div>
      </div>
    </div>
  );
}
