// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import {
  CheckCircle2,
  Clock,
  Globe,
  Lock,
  ShieldAlert,
  ShieldCheck,
} from "lucide-react";
import type { Metadata } from "next";
import Link from "next/link";
import { RuleR7WarRoom } from "@/components/audit/RuleR7WarRoom";
import { SecurityHeaderDiffTable } from "@/components/audit/SecurityHeaderDiffTable";
import { HonestBoundaryBanner } from "@/components/hud/HonestBoundaryBanner";
import { SectionFrame } from "@/components/hud/SectionFrame";
import { VoicePageHeader } from "@/components/hud/VoicePageHeader";
import { getAuditData, getWebForensicsBaseline } from "@/lib/data-loader";
import { buildPageMetadata } from "@/lib/metadata";

export const metadata: Metadata = buildPageMetadata({
  title: "White-Hat Cyber, SRE, DevSecOps & Passive Web Forensics",
  description:
    "Passive HTTP GET/HEAD security header matrix comparing right2solve.com, lefttosolve.com, and wiki.lefttosolve.com, 11-route latency/payload/TLS telemetry, live /api/web-forensics passive probe, honest credit where LTS excels, and 20 Cyber/SRE Rule R7 findings.",
  path: "/forensics",
  ogTitle: "White-Hat Cyber, SRE & Passive Web Forensics | right2solve",
  ogDescription:
    "3-origin security header diff, live passive /api/web-forensics check, latency/payload budgets, and explicit credit where lefttosolve.com excels.",
});

interface BaselineRouteRow {
  readonly url: string;
  readonly origin: string;
  readonly path: string;
  readonly http_status: number;
  readonly ttfb_ms: number;
  readonly total_ms: number;
  readonly payload_bytes: number;
  readonly content_type: string;
  readonly cache_control: string | null;
  readonly title_problem_count: number | null;
}

function parseBaselineRoutes(raw: readonly Record<string, unknown>[]): BaselineRouteRow[] {
  return raw.map((item) => {
    const headers =
      item.headers && typeof item.headers === "object"
        ? (item.headers as Record<string, unknown>)
        : {};
    const htmlSignals =
      item.html_signals && typeof item.html_signals === "object"
        ? (item.html_signals as Record<string, unknown>)
        : {};

    return {
      url: typeof item.url === "string" ? item.url : "",
      origin: typeof item.origin === "string" ? item.origin : "",
      path: typeof item.path === "string" ? item.path : "",
      http_status: typeof item.http_status === "number" ? item.http_status : 0,
      ttfb_ms: typeof item.ttfb_ms === "number" ? item.ttfb_ms : 0,
      total_ms: typeof item.total_ms === "number" ? item.total_ms : 0,
      payload_bytes: typeof item.payload_bytes === "number" ? item.payload_bytes : 0,
      content_type: typeof item.content_type === "string" ? item.content_type : "",
      cache_control: typeof headers["cache-control"] === "string" ? headers["cache-control"] : null,
      title_problem_count:
        typeof htmlSignals.title_problem_count === "number"
          ? htmlSignals.title_problem_count
          : null,
    };
  });
}

function formatBytes(bytes: number): string {
  if (bytes >= 1024 * 1024) return `${(bytes / (1024 * 1024)).toFixed(2)} MiB`;
  if (bytes >= 1024) return `${(bytes / 1024).toFixed(1)} KiB`;
  return `${bytes} B`;
}

export default function ForensicsPage() {
  const baseline = getWebForensicsBaseline();
  const audit = getAuditData();

  const routes = parseBaselineRoutes(baseline.routes);
  const cyberFindings = audit.findings.filter((f) => f.domain === "cyber_web");

  const ltsOrigin = baseline.origins.find((o) => o.target_origin === "https://lefttosolve.com");
  const wikiOrigin = baseline.origins.find(
    (o) => o.target_origin === "https://wiki.lefttosolve.com",
  );

  const honestCredits = [
    {
      title: "Modern TLS 1.3 Cipher Suite Across Both Origins",
      detail: `Both lefttosolve.com (${ltsOrigin?.tls_cipher ?? "TLSv1.3"}) and wiki.lefttosolve.com (${wikiOrigin?.tls_cipher ?? "TLSv1.3"}) negotiate 256-bit TLS 1.3 AEAD encryption with 1-year HSTS + includeSubDomains.`,
    },
    {
      title: "wiki.lefttosolve.com 10-Directive CSP & X-Frame-Options: DENY",
      detail:
        "The separate wiki origin enforces default-src 'self', script-src 'self', object-src 'none', base-uri 'none', frame-ancestors 'none', and X-Frame-Options: DENY — markedly stricter than the main origin.",
    },
    {
      title: `Ultra-Lean ${(wikiOrigin?.payload_bytes ?? 6803).toLocaleString("en-US")} B (${formatBytes(wikiOrigin?.payload_bytes ?? 6803)}) Wiki HTML Shell & 353 B /api/info Endpoint`,
      detail: `wiki.lefttosolve.com/ delivers a compact ${(wikiOrigin?.payload_bytes ?? 6803).toLocaleString("en-US")} B (${formatBytes(wikiOrigin?.payload_bytes ?? 6803)}) HTML shell, while /api/info responds in 353 B with default-src 'none' CSP and 0 build failures across 1,020,668 declarations.`,
    },
    {
      title: "Baseline Accessibility & Content-Type Hygiene on Main Origin",
      detail:
        "lefttosolve.com includes lang=\"en\", a working skip-to-main navigation link (has_skip_link: true), X-Content-Type-Options: nosniff, and Referrer-Policy: strict-origin-when-cross-origin.",
    },
  ] as const;

  return (
    <main id="main" className="mx-auto max-w-7xl space-y-8 px-4 py-7 sm:px-6 sm:py-10">
      <VoicePageHeader
        section="forensics"
        variant="crimson"
        metaPills={[
          { label: "Methodology", value: "Passive GET/HEAD Only", tone: "emerald" },
          { label: "Excluded", value: "/api/desk & /api/verdict", tone: "steel" },
          { label: "Routes Captured", value: String(routes.length), tone: "steel" },
          { label: "Cyber/SRE Findings", value: String(cyberFindings.length), tone: "crimson" },
          { label: "Target Grade", value: "A+ Headers (0 unsafe-eval)", tone: "emerald" },
        ]}
      />

      {/* 1. 3-Origin Security Header Diff + Live Passive Probe Button */}
      <SectionFrame
        id="headers"
        eyebrow="3-ORIGIN SECURITY HEADER & POSTURE DIFF"
        title="right2solve.com vs lefttosolve.com vs wiki.lefttosolve.com"
        subtitle="Click Re-Run Passive Check to execute an allowlisted, 64 KB-capped, 5,000 ms-bounded read-only probe via /api/web-forensics (gracefully degrades to pinned_baseline when offline or probe-disabled)."
        badge="LIVE PASSIVE PROBE"
      >
        <SecurityHeaderDiffTable
          initialOrigins={baseline.origins}
          initialCheckedUtc={baseline.checked_utc}
          initialFreshness="pinned_snapshot"
        />
      </SectionFrame>

      {/* 2. Latency, Payload, SEO & TLS Telemetry Across All 11 Captured Routes */}
      <SectionFrame
        id="telemetry"
        eyebrow="PASSIVE ROUTE TELEMETRY (2026-12-05 UTC)"
        title="Latency, Payload, Cache-Control & TLS 1.3 Audit Across 11 Public Routes"
        subtitle={baseline.capture_policy}
        badge={`${routes.length} ROUTES AUDITED`}
      >
        <div className="space-y-4">
          {/* TLS & SEO Quick Callouts */}
          <div className="grid gap-3 sm:grid-cols-3">
            <div className="rounded-md border border-[#10b981]/35 bg-[#0b0b10] p-3.5 font-mono text-xs">
              <p className="flex items-center gap-1.5 text-[10px] font-bold uppercase tracking-wider text-[#34d399]">
                <Lock className="h-3.5 w-3.5" aria-hidden="true" />
                <span>Verified TLS Handshake</span>
              </p>
              <p className="mt-1.5 font-semibold text-[#f5f2f0]">
                {ltsOrigin?.tls_cipher ?? "TLSv1.3 TLS_AES_256_GCM_SHA384 (256-bit)"}
              </p>
              <p className="mt-0.5 text-[10px] text-[#94a3b8]">
                Observed via read-only Python ssl handshake on both origins
              </p>
            </div>

            <div className="rounded-md border border-[#ff4d6d]/35 bg-[#0b0b10] p-3.5 font-mono text-xs">
              <p className="flex items-center gap-1.5 text-[10px] font-bold uppercase tracking-wider text-[#ff4d6d]">
                <ShieldAlert className="h-3.5 w-3.5" aria-hidden="true" />
                <span>Largest Unpaginated Payloads</span>
              </p>
              <p className="font-mono-tabular mt-1.5 font-semibold text-[#f5f2f0]">
                /sitemap.xml: 4.21 MiB · /api/stats: 2.34 MiB
              </p>
              <p className="mt-0.5 text-[10px] text-[#94a3b8]">
                Plus 15.81 MiB /api/solved vs right2solve &lt; 25 KiB/page pagination
              </p>
            </div>

            <div className="rounded-md border border-[#f59e0b]/35 bg-[#0b0b10] p-3.5 font-mono text-xs">
              <p className="flex items-center gap-1.5 text-[10px] font-bold uppercase tracking-wider text-[#fbbf24]">
                <Clock className="h-3.5 w-3.5" aria-hidden="true" />
                <span>Broken &amp; Slow Routes</span>
              </p>
              <p className="font-mono-tabular mt-1.5 font-semibold text-[#f5f2f0]">
                /countries: HTTP 404 (2,831 ms TTFB)
              </p>
              <p className="mt-0.5 text-[10px] text-[#94a3b8]">
                Stale 54,351 &lt;title&gt; count vs 42,404 live on /
              </p>
            </div>
          </div>

          {/* Desktop Route Table */}
          <div className="hidden overflow-x-auto rounded-lg border border-[#94a3b8]/20 bg-[#0b0b10] md:block">
            <table className="w-full min-w-[780px] border-collapse text-left font-mono text-xs">
              <thead>
                <tr className="border-b border-[#94a3b8]/20 bg-[#12121a] text-[10px] uppercase tracking-[0.12em] text-[#94a3b8]">
                  <th className="px-3 py-2.5">Origin &amp; Path</th>
                  <th className="px-3 py-2.5 text-center">HTTP</th>
                  <th className="px-3 py-2.5 text-right">TTFB</th>
                  <th className="px-3 py-2.5 text-right">Total</th>
                  <th className="px-3 py-2.5 text-right">Payload</th>
                  <th className="px-3 py-2.5">Cache-Control</th>
                </tr>
              </thead>
              <tbody className="divide-y divide-[#94a3b8]/12">
                {routes.map((r) => {
                  const isError = r.http_status >= 400;
                  const isHuge = r.payload_bytes > 500_000;
                  const host = r.origin.replace("https://", "");
                  return (
                    <tr key={r.url} className="hover:bg-[#12121a]/70">
                      <td className="px-3 py-2.5">
                        <span className="text-[#94a3b8]">{host}</span>
                        <span className="font-semibold text-[#f5f2f0]">{r.path}</span>
                        {r.title_problem_count !== null ? (
                          <span className="ml-2 rounded border border-[#94a3b8]/25 bg-[#12121a] px-1.5 py-0.5 text-[10px] text-[#cbd5e1]">
                            title: {r.title_problem_count.toLocaleString("en-US")}
                          </span>
                        ) : null}
                      </td>
                      <td className="px-3 py-2.5 text-center">
                        <span
                          className={`rounded border px-2 py-0.5 text-[10px] font-bold ${
                            isError
                              ? "border-[#ff1e38]/55 bg-[#7f0019]/35 text-[#ff4d6d]"
                              : "border-[#10b981]/40 bg-[#10b981]/12 text-[#34d399]"
                          }`}
                        >
                          {r.http_status}
                        </span>
                      </td>
                      <td
                        className={`font-mono-tabular px-3 py-2.5 text-right ${
                          r.ttfb_ms >= 1000 ? "font-semibold text-[#fbbf24]" : "text-[#cbd5e1]"
                        }`}
                      >
                        {r.ttfb_ms.toLocaleString("en-US")} ms
                      </td>
                      <td className="font-mono-tabular px-3 py-2.5 text-right text-[#94a3b8]">
                        {r.total_ms.toLocaleString("en-US")} ms
                      </td>
                      <td
                        className={`font-mono-tabular px-3 py-2.5 text-right ${
                          isHuge ? "font-bold text-[#ff4d6d]" : "text-[#f5f2f0]"
                        }`}
                      >
                        {formatBytes(r.payload_bytes)}
                      </td>
                      <td className="max-w-[240px] truncate px-3 py-2.5 text-[11px] text-[#94a3b8]">
                        {r.cache_control ?? "—"}
                      </td>
                    </tr>
                  );
                })}
              </tbody>
            </table>
          </div>

          {/* Mobile Route Cards (< md) */}
          <div className="grid gap-2.5 md:hidden">
            {routes.map((r) => {
              const isError = r.http_status >= 400;
              return (
                <div
                  key={r.url}
                  className="rounded-md border border-[#94a3b8]/20 bg-[#0b0b10] p-3 font-mono text-xs"
                >
                  <div className="flex items-center justify-between gap-2">
                    <span className="truncate font-semibold text-[#f5f2f0]">
                      {r.origin.replace("https://", "")}
                      {r.path}
                    </span>
                    <span
                      className={`shrink-0 rounded border px-1.5 py-0.5 text-[10px] font-bold ${
                        isError
                          ? "border-[#ff1e38]/55 bg-[#7f0019]/35 text-[#ff4d6d]"
                          : "border-[#10b981]/40 bg-[#10b981]/12 text-[#34d399]"
                      }`}
                    >
                      HTTP {r.http_status}
                    </span>
                  </div>
                  <div className="mt-2 flex flex-wrap gap-x-4 gap-y-1 text-[11px] text-[#94a3b8]">
                    <span>
                      TTFB: <strong className="text-[#f5f2f0]">{r.ttfb_ms} ms</strong>
                    </span>
                    <span>
                      Total: <strong className="text-[#cbd5e1]">{r.total_ms} ms</strong>
                    </span>
                    <span>
                      Size: <strong className="text-[#f5f2f0]">{formatBytes(r.payload_bytes)}</strong>
                    </span>
                  </div>
                </div>
              );
            })}
          </div>
        </div>
      </SectionFrame>

      {/* 3. Explicit Honest Credit — What lefttosolve.com Gets Right */}
      <SectionFrame
        id="honest-credit"
        eyebrow="BALANCED SECURITY ASSESSMENT"
        title="Honest Credit — What lefttosolve.com Gets Right"
        subtitle="Credible security audits report strengths with the same specificity as defects. These four controls were verified directly in passive captures."
        badge="VERIFIED STRENGTHS"
      >
        <div className="grid gap-4 md:grid-cols-2">
          {honestCredits.map((credit) => (
            <div
              key={credit.title}
              className="rounded-md border border-[#10b981]/30 bg-[#10b981]/6 p-4"
            >
              <h3 className="flex items-center gap-2 font-mono text-xs font-bold text-[#34d399]">
                <CheckCircle2 className="h-4 w-4 shrink-0" aria-hidden="true" />
                <span>{credit.title}</span>
              </h3>
              <p className="mt-2 text-xs leading-relaxed text-[#cbd5e1]">{credit.detail}</p>
            </div>
          ))}
        </div>
      </SectionFrame>

      {/* 4. All 20 Passive Cyber, SRE & Web Rule R7 Findings */}
      <SectionFrame
        id="cyber-r7"
        eyebrow="DOMAIN II RULE R7 FINDINGS"
        title={`All ${cyberFindings.length} Passive Cyber, SRE & Web Findings`}
        subtitle="Two strictly unique findings in every one of the 10 Rule R7 classes, each paired with the implemented engineering control inside right2solve.com."
        actions={
          <Link
            href="/audit"
            className="inline-flex items-center gap-1.5 rounded border border-[#ff4d6d]/55 bg-[#7f0019]/35 px-3 py-1.5 font-mono text-xs font-semibold text-[#f5f2f0] hover:bg-[#dc143c]"
          >
            <Globe className="h-3.5 w-3.5" aria-hidden="true" />
            <span>View Full 52-Finding War Room</span>
          </Link>
        }
      >
        <RuleR7WarRoom findings={audit.findings} initialDomain="cyber_web" />
      </SectionFrame>

      {/* 5. Ethics Callout + Honest Boundary */}
      <div className="flex items-start gap-3 rounded-lg border border-[#10b981]/35 bg-[#0b0b10] p-4 font-mono text-xs text-[#cbd5e1]">
        <ShieldCheck className="mt-0.5 h-4 w-4 shrink-0 text-[#34d399]" aria-hidden="true" />
        <p>
          <strong>White-Hat Passive Ethics Covenant:</strong> Zero fuzzing, zero authentication
          probing, zero calls to <code>/api/desk/</code> or <code>/api/verdict</code>, zero
          weaponized PoCs. All observations derive exclusively from standard public HTTP GET/HEAD
          requests and public GitHub source inspection.
        </p>
      </div>

      <HonestBoundaryBanner compact />
    </main>
  );
}
