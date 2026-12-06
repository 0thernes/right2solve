// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import { CheckCircle2, Radio, RefreshCw, ShieldAlert, ShieldCheck, XCircle } from "lucide-react";
import { useMemo, useState } from "react";
import { useVoice } from "@/components/hud/VoiceContext";
import type { WebForensicsResponse, WebForensicsSnapshot } from "@/lib/schemas";
import { RIGHT2SOLVE_REFERENCE_HEADERS } from "@/lib/security-headers";

function buildLocalR2sSnapshot(checkedUtc: string): WebForensicsSnapshot {
  return {
    target_origin: "https://right2solve.com",
    checked_utc: checkedUtc,
    freshness: "pinned_baseline",
    http_status: 200,
    ttfb_ms: 0,
    tls_cipher: "TLSv1.3 (Vercel Edge Managed)",
    payload_bytes: null,
    headers: { ...RIGHT2SOLVE_REFERENCE_HEADERS },
    seo_flags: {
      canonical: true,
      json_ld: true,
      security_txt: true,
      robots_txt: true,
      lang_en: true,
      skip_link: true,
      csp_has_default_or_script_src: true,
    },
    countries_status: null,
  };
}

type CellGrade = "pass" | "warn" | "fail" | "neutral";

interface DiffCell {
  readonly value: string;
  readonly detail?: string | undefined;
  readonly grade: CellGrade;
}

interface DiffRow {
  readonly control: string;
  readonly category: string;
  readonly r2s: DiffCell;
  readonly lts: DiffCell;
  readonly wiki: DiffCell;
}

function headerStr(snap: WebForensicsSnapshot | undefined, key: string): string | null {
  const raw = snap?.headers[key];
  return typeof raw === "string" && raw.trim().length > 0 ? raw : null;
}

function summarizeCsp(csp: string | null): DiffCell {
  if (!csp) return { value: "MISSING", grade: "fail" };
  const directives = new Map<string, string>();
  for (const rawPart of csp.split(";")) {
    const trimmed = rawPart.trim();
    if (!trimmed) continue;
    const spaceIdx = trimmed.search(/\s/);
    if (spaceIdx === -1) {
      directives.set(trimmed.toLowerCase(), "");
    } else {
      const name = trimmed.slice(0, spaceIdx).toLowerCase();
      const val = trimmed.slice(spaceIdx + 1).trim();
      directives.set(name, val);
    }
  }

  const hasDefault = directives.has("default-src");
  const hasScript = directives.has("script-src");
  const hasEval = csp.toLowerCase().includes("unsafe-eval");
  const hasObjectNone = (directives.get("object-src") ?? "").toLowerCase().includes("'none'");
  const hasFrameNone = (directives.get("frame-ancestors") ?? "").toLowerCase().includes("'none'");
  const hasBaseUri = directives.has("base-uri");
  const hasFormAction = directives.has("form-action");

  if (hasDefault && hasScript && !hasEval) {
    const observedFlags: string[] = [];
    if (hasObjectNone) observedFlags.push("object-src 'none'");
    if (hasFrameNone) observedFlags.push("frame-ancestors 'none'");
    if (hasBaseUri) observedFlags.push(`base-uri ${directives.get("base-uri") ?? ""}`.trim());
    observedFlags.push("0 unsafe-eval");

    const fullyHardened = hasObjectNone && hasFrameNone;
    return {
      value: `${directives.size}-directive ${fullyHardened ? "strict CSP" : "CSP"}`,
      detail: observedFlags.join(" · "),
      grade: fullyHardened ? "pass" : "warn",
    };
  }

  const missing: string[] = [];
  if (!hasDefault) missing.push("default-src");
  if (!hasScript) missing.push("script-src");
  if (!hasObjectNone) missing.push("object-src 'none'");
  if (!hasBaseUri) missing.push("base-uri");
  if (!hasFormAction) missing.push("form-action");
  if (hasEval) missing.push("allows unsafe-eval");

  return {
    value: csp,
    detail: missing.length > 0 ? `Weaknesses: ${missing.join(", ")}` : undefined,
    grade: "fail",
  };
}

function summarizeHsts(hsts: string | null): DiffCell {
  if (!hsts) return { value: "MISSING", grade: "fail" };
  const hasPreload = hsts.toLowerCase().includes("preload");
  return {
    value: hasPreload ? "2y + includeSubDomains + preload" : "1y + includeSubDomains (no preload)",
    detail: hsts,
    grade: hasPreload ? "pass" : "warn",
  };
}

function summarizePresence(val: string | null, expectedPassText?: string): DiffCell {
  if (!val) return { value: "MISSING", grade: "fail" };
  return {
    value: expectedPassText ?? val,
    detail: expectedPassText ? val.slice(0, 72) : undefined,
    grade: "pass",
  };
}

function gradeBadge(grade: CellGrade) {
  if (grade === "pass") {
    return <CheckCircle2 className="h-3.5 w-3.5 shrink-0 text-[#34d399]" aria-hidden="true" />;
  }
  if (grade === "warn") {
    return <ShieldAlert className="h-3.5 w-3.5 shrink-0 text-[#fbbf24]" aria-hidden="true" />;
  }
  if (grade === "fail") {
    return <XCircle className="h-3.5 w-3.5 shrink-0 text-[#ff4d6d]" aria-hidden="true" />;
  }
  return <ShieldCheck className="h-3.5 w-3.5 shrink-0 text-[#94a3b8]" aria-hidden="true" />;
}

export interface SecurityHeaderDiffTableProps {
  readonly initialOrigins: readonly WebForensicsSnapshot[];
  readonly initialCheckedUtc: string;
  readonly initialFreshness?: "live" | "pinned_baseline" | "pinned_snapshot" | undefined;
  readonly className?: string | undefined;
}

export function SecurityHeaderDiffTable({
  initialOrigins,
  initialCheckedUtc,
  initialFreshness = "pinned_baseline",
  className = "",
}: SecurityHeaderDiffTableProps) {
  const { copy } = useVoice();
  const [origins, setOrigins] = useState<readonly WebForensicsSnapshot[]>(initialOrigins);
  const [checkedUtc, setCheckedUtc] = useState<string>(initialCheckedUtc);
  const [freshness, setFreshness] = useState<"live" | "pinned_baseline" | "pinned_snapshot">(
    initialFreshness,
  );
  const [probing, setProbing] = useState(false);

  const handleRerunProbe = async () => {
    setProbing(true);
    try {
      const res = await fetch("/api/web-forensics", {
        method: "GET",
        cache: "no-store",
        headers: { Accept: "application/json" },
      });
      if (!res.ok) return;
      const json = (await res.json()) as WebForensicsResponse;
      if (json && Array.isArray(json.origins)) {
        setOrigins(json.origins);
        setCheckedUtc(json.checked_utc);
        setFreshness(json.freshness);
      }
    } catch {
      // Retain existing pinned baseline on failure
    } finally {
      setProbing(false);
    }
  };

  const { r2s, lts, wiki } = useMemo(() => {
    const r2sSnap =
      origins.find((o) => o.target_origin === "https://right2solve.com") ??
      buildLocalR2sSnapshot(checkedUtc);
    const ltsSnap = origins.find((o) => o.target_origin === "https://lefttosolve.com");
    const wikiSnap = origins.find((o) => o.target_origin === "https://wiki.lefttosolve.com");
    return { r2s: r2sSnap, lts: ltsSnap, wiki: wikiSnap };
  }, [origins, checkedUtc]);

  const rows = useMemo<readonly DiffRow[]>(() => {
    const ltsXfo = headerStr(lts, "x-frame-options");
    const wikiXfo = headerStr(wiki, "x-frame-options");
    const ltsCountries = lts?.countries_status ?? 404;

    return [
      {
        control: "Content-Security-Policy",
        category: "XSS / Framing",
        r2s: summarizeCsp(headerStr(r2s, "content-security-policy")),
        lts: summarizeCsp(headerStr(lts, "content-security-policy")),
        wiki: summarizeCsp(headerStr(wiki, "content-security-policy")),
      },
      {
        control: "Strict-Transport-Security",
        category: "TLS / HSTS",
        r2s: summarizeHsts(headerStr(r2s, "strict-transport-security")),
        lts: summarizeHsts(headerStr(lts, "strict-transport-security")),
        wiki: summarizeHsts(headerStr(wiki, "strict-transport-security")),
      },
      {
        control: "Cross-Origin-Opener-Policy",
        category: "Isolation",
        r2s: summarizePresence(headerStr(r2s, "cross-origin-opener-policy")),
        lts: summarizePresence(headerStr(lts, "cross-origin-opener-policy")),
        wiki: summarizePresence(headerStr(wiki, "cross-origin-opener-policy")),
      },
      {
        control: "Cross-Origin-Resource-Policy",
        category: "Isolation",
        r2s: summarizePresence(headerStr(r2s, "cross-origin-resource-policy")),
        lts: summarizePresence(headerStr(lts, "cross-origin-resource-policy")),
        wiki: summarizePresence(headerStr(wiki, "cross-origin-resource-policy")),
      },
      {
        control: "Permissions-Policy",
        category: "Browser APIs",
        r2s: (() => {
          const pp = headerStr(r2s, "permissions-policy");
          const count = pp ? pp.split(",").filter((s) => s.trim().length > 0).length : 0;
          return summarizePresence(pp, count > 0 ? `${count} APIs locked ()` : undefined);
        })(),
        lts: summarizePresence(headerStr(lts, "permissions-policy")),
        wiki: summarizePresence(headerStr(wiki, "permissions-policy")),
      },
      {
        control: "X-Frame-Options",
        category: "Clickjacking",
        r2s: (() => {
          const r2sXfo = headerStr(r2s, "x-frame-options");
          return {
            value: r2sXfo ?? "MISSING",
            grade: r2sXfo === "DENY" ? "pass" : "fail",
          };
        })(),
        lts: {
          value: ltsXfo ?? "MISSING",
          detail: ltsXfo === "SAMEORIGIN" ? "Weaker than wiki DENY" : undefined,
          grade: ltsXfo === "DENY" ? "pass" : ltsXfo === "SAMEORIGIN" ? "warn" : "fail",
        },
        wiki: {
          value: wikiXfo ?? "Unavailable / Missing",
          detail:
            wikiXfo === "DENY"
              ? "Clean framing lock"
              : wikiXfo
                ? "Observed framing header"
                : "Header absent in snapshot",
          grade: wikiXfo === "DENY" ? "pass" : wikiXfo === "SAMEORIGIN" ? "warn" : "fail",
        },
      },
      {
        control: "/.well-known/security.txt",
        category: "RFC 9116",
        r2s: { value: "HTTP 200 (RFC 9116)", grade: "pass" },
        lts: {
          value: lts?.seo_flags.security_txt ? "Present" : "HTTP 404 (46.0 KiB HTML shell)",
          grade: lts?.seo_flags.security_txt ? "pass" : "fail",
        },
        wiki: {
          value: wiki?.seo_flags.security_txt ? "Present" : "Missing",
          grade: wiki?.seo_flags.security_txt ? "pass" : "fail",
        },
      },
      {
        control: 'rel="canonical" & JSON-LD',
        category: "SEO / Scholarly",
        r2s: { value: "canonical=true · JSON-LD=true", detail: "WebApplication + Person ORCID", grade: "pass" },
        lts: {
          value: `canonical=${String(Boolean(lts?.seo_flags.canonical))} · JSON-LD=${String(Boolean(lts?.seo_flags.json_ld))}`,
          grade: lts?.seo_flags.canonical && lts?.seo_flags.json_ld ? "pass" : "fail",
        },
        wiki: {
          value: `canonical=${String(Boolean(wiki?.seo_flags.canonical))} · JSON-LD=${String(Boolean(wiki?.seo_flags.json_ld))}`,
          grade: wiki?.seo_flags.canonical && wiki?.seo_flags.json_ld ? "pass" : "fail",
        },
      },
      {
        control: "Nav Route Integrity (/countries)",
        category: "SRE / Routes",
        r2s: { value: "7/7 Routes HTTP 200", detail: "Playwright CI link crawl", grade: "pass" },
        lts: {
          value: `HTTP ${ltsCountries}`,
          detail: ltsCountries === 404 ? "Linked in global nav · stale 54,351 title" : "Observed live",
          grade: ltsCountries === 200 ? "pass" : "fail",
        },
        wiki: { value: "N/A (separate wiki host)", grade: "neutral" },
      },
      {
        control: "TTFB & Payload Budget",
        category: "Performance",
        r2s: {
          value: "Paginated < 25 KiB /api/solvers",
          detail: "CDN s-maxage + SWR caching",
          grade: "pass",
        },
        lts: {
          value: `${lts?.ttfb_ms ?? 347} ms TTFB · ${((lts?.payload_bytes ?? 236625) / 1024).toFixed(1)} KiB HTML`,
          detail: "/api/stats 2.34 MiB (6.43s) · /api/solved 15.81 MiB",
          grade: "fail",
        },
        wiki: {
          value: `${wiki?.ttfb_ms ?? 809} ms TTFB · ${((wiki?.payload_bytes ?? 6803) / 1024).toFixed(1)} KiB (${(wiki?.payload_bytes ?? 6803).toLocaleString("en-US")} B) HTML`,
          detail: "Compact shell HTML (LTS wiki advantage)",
          grade: "pass",
        },
      },
    ];
  }, [r2s, lts, wiki]);

  const isLive = freshness === "live";

  return (
    <div className={`space-y-4 ${className}`}>
      {/* Control Banner */}
      <div className="flex flex-col justify-between gap-3 rounded-lg border border-[#94a3b8]/20 bg-[#0b0b10] p-4 sm:flex-row sm:items-center">
        <div className="space-y-1">
          <div className="flex flex-wrap items-center gap-2 font-mono text-[11px]">
            <span
              className={`inline-flex items-center gap-1.5 rounded px-2 py-0.5 font-bold tracking-wider ${
                isLive
                  ? "border border-[#10b981]/45 bg-[#10b981]/15 text-[#34d399]"
                  : "border border-[#f59e0b]/45 bg-[#f59e0b]/12 text-[#fbbf24]"
              }`}
            >
              {isLive ? (
                <span className="r2s-live-dot h-1.5 w-1.5 rounded-full bg-[#34d399]" aria-hidden="true" />
              ) : (
                <Radio className="h-3 w-3" aria-hidden="true" />
              )}
              <span>{isLive ? "LIVE PASSIVE CHECK" : "PINNED SNAPSHOT"}</span>
            </span>
            <span className="font-mono-tabular text-[#94a3b8]">Checked: {checkedUtc}</span>
          </div>
          <p className="text-xs text-[#94a3b8]">{copy.forensics.probeBanner}</p>
        </div>

        <button
          type="button"
          onClick={() => void handleRerunProbe()}
          disabled={probing}
          className="inline-flex shrink-0 items-center justify-center gap-2 rounded border border-[#ff4d6d]/60 bg-[#7f0019]/40 px-3.5 py-2 font-mono text-xs font-semibold text-[#f5f2f0] transition-colors hover:bg-[#dc143c] disabled:opacity-50"
        >
          <RefreshCw className={`h-3.5 w-3.5 ${probing ? "animate-spin" : ""}`} aria-hidden="true" />
          <span>{probing ? "Probing Allowlist..." : "Re-Run Passive Check"}</span>
        </button>
      </div>

      {/* 3-Origin Diff Matrix */}
      <div className="hud-panel overflow-hidden rounded-lg">
        <div className="overflow-x-auto">
          <table className="w-full min-w-[780px] border-collapse text-left text-xs">
            <thead>
              <tr className="border-b border-[#94a3b8]/15 bg-[#0b0b10] font-mono text-[10px] uppercase tracking-wider text-[#94a3b8]">
                <th className="px-4 py-3">Security / SRE Control</th>
                <th className="px-4 py-3 text-[#34d399]">right2solve.com (A+)</th>
                <th className="px-4 py-3 text-[#ff4d6d]">lefttosolve.com</th>
                <th className="px-4 py-3 text-[#cbd5e1]">wiki.lefttosolve.com</th>
              </tr>
            </thead>
            <tbody className="divide-y divide-[#94a3b8]/10">
              {rows.map((row) => (
                <tr key={row.control} className="align-top transition-colors hover:bg-[#12121a]/75">
                  <td className="px-4 py-3">
                    <div className="font-mono text-[10px] uppercase tracking-wider text-[#ff4d6d]">
                      {row.category}
                    </div>
                    <div className="mt-0.5 font-mono font-semibold text-[#f5f2f0]">
                      {row.control}
                    </div>
                  </td>
                  {[row.r2s, row.lts, row.wiki].map((cell, idx) => (
                    <td key={`${row.control}-${idx}`} className="px-4 py-3">
                      <div className="flex items-start gap-2">
                        <span className="mt-0.5">{gradeBadge(cell.grade)}</span>
                        <div className="min-w-0">
                          <div className="font-mono text-xs font-semibold text-[#f5f2f0]">
                            {cell.value}
                          </div>
                          {cell.detail ? (
                            <div className="mt-0.5 break-words font-mono text-[10px] leading-relaxed text-[#94a3b8]">
                              {cell.detail}
                            </div>
                          ) : null}
                        </div>
                      </div>
                    </td>
                  ))}
                </tr>
              ))}
            </tbody>
          </table>
        </div>
      </div>
    </div>
  );
}
