// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import { Activity, AlertTriangle, Radio, RefreshCw } from "lucide-react";
import { useCallback, useEffect, useState } from "react";
import type { LiveDeltaResponse } from "@/lib/schemas";

const INITIAL_PINNED_DELTA: LiveDeltaResponse = {
  checked_utc: "2026-12-05T05:35:27Z",
  freshness: "pinned_baseline",
  probes: [
    {
      target: "https://lefttosolve.com/",
      freshness: "pinned_baseline",
      http_status: 200,
      ttfb_ms: 347,
      observed_title_count: 42404,
      paper_count: null,
    },
    {
      target: "https://lefttosolve.com/countries",
      freshness: "pinned_baseline",
      http_status: 404,
      ttfb_ms: 2831,
      observed_title_count: 54351,
      paper_count: null,
    },
    {
      target:
        "https://raw.githubusercontent.com/0thernes/0thernes-research-archive/main/registry/PAPERS.json",
      freshness: "pinned_baseline",
      http_status: 200,
      ttfb_ms: 0,
      observed_title_count: null,
      paper_count: 40,
    },
  ],
};

function formatUtcShort(iso: string): string {
  const d = new Date(iso);
  if (Number.isNaN(d.getTime())) return iso;
  return `${d.toISOString().slice(0, 16).replace("T", " ")} UTC`;
}

export interface LiveDeltaTickerProps {
  readonly initialData?: LiveDeltaResponse | undefined;
}

export function LiveDeltaTicker({ initialData }: LiveDeltaTickerProps) {
  const [data, setData] = useState<LiveDeltaResponse>(initialData ?? INITIAL_PINNED_DELTA);
  const [refreshing, setRefreshing] = useState(false);

  const fetchDelta = useCallback(async () => {
    setRefreshing(true);
    try {
      const res = await fetch("/api/live-delta", {
        method: "GET",
        cache: "no-store",
        headers: { Accept: "application/json" },
      });
      if (!res.ok) return;
      const json = (await res.json()) as LiveDeltaResponse;
      if (json && Array.isArray(json.probes)) {
        setData(json);
      }
    } catch {
      // Retain pinned baseline silently on abort/offline
    } finally {
      setRefreshing(false);
    }
  }, []);

  useEffect(() => {
    const controller = new AbortController();
    fetch("/api/live-delta", {
      method: "GET",
      headers: { Accept: "application/json" },
      signal: controller.signal,
    })
      .then((res) => (res.ok ? (res.json() as Promise<LiveDeltaResponse>) : null))
      .then((json) => {
        if (json && Array.isArray(json.probes)) {
          setData(json);
        }
      })
      .catch(() => undefined);
    return () => controller.abort();
  }, []);

  const homeProbe = data.probes.find((p) => p.target === "https://lefttosolve.com/");
  const countriesProbe = data.probes.find((p) => p.target === "https://lefttosolve.com/countries");
  const archiveProbe = data.probes.find((p) => p.target.includes("PAPERS.json"));
  const isLive = data.freshness === "live";

  return (
    <div
      role="region"
      aria-label="Passive live telemetry ticker"
      className="border-b border-[#94a3b8]/15 bg-[#0b0b10]/95"
    >
      <div className="mx-auto flex max-w-7xl flex-wrap items-center justify-between gap-x-3 gap-y-1.5 px-4 py-1.5 font-mono text-[11px] sm:px-6">
        <div className="flex flex-wrap items-center gap-x-3 gap-y-1">
          {/* Freshness Badge */}
          <span
            className={`inline-flex items-center gap-1.5 rounded px-2 py-0.5 font-semibold tracking-wider ${
              isLive
                ? "border border-[#10b981]/45 bg-[#10b981]/15 text-[#34d399]"
                : "border border-[#f59e0b]/40 bg-[#f59e0b]/12 text-[#fbbf24]"
            }`}
          >
            {isLive ? (
              <span className="r2s-live-dot h-1.5 w-1.5 rounded-full bg-[#34d399]" aria-hidden="true" />
            ) : (
              <Radio className="h-3 w-3" aria-hidden="true" />
            )}
            <span>{isLive ? "LIVE PASSIVE PROBE" : "PINNED SNAPSHOT"}</span>
          </span>

          {/* LTS Home Counter + TTFB */}
          <span className="inline-flex items-center gap-1.5 text-[#94a3b8]">
            <Activity className="h-3 w-3 text-[#ff4d6d]" aria-hidden="true" />
            <span className="text-[#f5f2f0]">LTS /:</span>
            <span className="font-mono-tabular text-[#f5f2f0]">
              {homeProbe?.observed_title_count?.toLocaleString("en-US") ?? "42,404"} open
            </span>
            <span className="text-[#94a3b8]">
              ({homeProbe?.http_status ?? 200} · {homeProbe?.ttfb_ms ?? 347} ms)
            </span>
          </span>

          {/* LTS /countries 404 Regression */}
          <span className="inline-flex items-center gap-1.5 text-[#94a3b8]">
            <AlertTriangle className="h-3 w-3 text-[#ff1e38]" aria-hidden="true" />
            <span>LTS /countries:</span>
            <span
              className={`font-mono-tabular font-semibold ${
                (countriesProbe?.http_status ?? 404) === 404
                  ? "text-[#ff4d6d]"
                  : "text-[#34d399]"
              }`}
            >
              HTTP {countriesProbe?.http_status ?? 404}
            </span>
            {countriesProbe?.observed_title_count ? (
              <span className="hidden text-[#94a3b8] xl:inline">
                (shell: {countriesProbe.observed_title_count.toLocaleString("en-US")})
              </span>
            ) : null}
          </span>

          {/* 0thernes Archive Papers */}
          <span className="hidden items-center gap-1.5 text-[#94a3b8] lg:inline-flex">
            <span>0thernes:</span>
            <span className="font-mono-tabular font-semibold text-[#34d399]">
              {archiveProbe?.paper_count ?? 40} Tier-I Papers
            </span>
            <span className="hidden text-[#94a3b8] xl:inline">(LTS /papers: 0)</span>
          </span>
        </div>

        {/* Timestamp & Passive Refresh */}
        <div className="flex items-center gap-2 text-[#94a3b8]">
          <span className="font-mono-tabular text-[10px]">{formatUtcShort(data.checked_utc)}</span>
          <button
            type="button"
            onClick={() => void fetchDelta()}
            disabled={refreshing}
            aria-label="Re-run passive live delta check"
            className="inline-flex items-center gap-1 rounded border border-[#94a3b8]/25 bg-[#12121a] px-2 py-0.5 text-[10px] text-[#f5f2f0] transition-colors hover:border-[#ff4d6d]/60 disabled:opacity-50"
          >
            <RefreshCw
              className={`h-2.5 w-2.5 ${refreshing ? "animate-spin" : ""}`}
              aria-hidden="true"
            />
            <span>Probe</span>
          </button>
        </div>
      </div>
    </div>
  );
}
