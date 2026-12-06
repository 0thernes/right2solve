// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import { getScorecardData, getWebForensicsBaseline } from "@/lib/data-loader";
import {
  type LiveDeltaResponse,
  type LiveProbeItem,
  type WebForensicsResponse,
  type WebForensicsSnapshot,
} from "@/lib/schemas";
import { RIGHT2SOLVE_REFERENCE_HEADERS } from "@/lib/security-headers";

export const PROBE_URL_LTS_HOME = "https://lefttosolve.com/";
export const PROBE_URL_LTS_COUNTRIES = "https://lefttosolve.com/countries";
export const PROBE_URL_ARCHIVE_PAPERS =
  "https://raw.githubusercontent.com/0thernes/0thernes-research-archive/main/registry/PAPERS.json";

/**
 * Hardcoded HTTPS-only passive allowlist (zero user-supplied URLs, zero SSRF).
 * Strictly excludes /api/desk/ and /api/verdict per SECURITY.md and ADR-0004.
 */
export const ALLOWED_PROBE_URLS: ReadonlySet<string> = new Set([
  PROBE_URL_LTS_HOME,
  PROBE_URL_LTS_COUNTRIES,
  PROBE_URL_ARCHIVE_PAPERS,
]);

const HTML_HOME_MAX_BYTES = 64 * 1024;
const HTML_COUNTRIES_MAX_BYTES = 32 * 1024;
const ARCHIVE_JSON_MAX_BYTES = 512 * 1024;
const DEFAULT_PROBE_TIMEOUT_MS = 5000;
const MAX_PROBE_TIMEOUT_MS = 5500;
const PROBE_USER_AGENT = "right2solve-passive-audit/1.0 (+https://right2solve.com)";

const CAPTURED_HEADER_KEYS = [
  "content-security-policy",
  "strict-transport-security",
  "x-frame-options",
  "x-content-type-options",
  "referrer-policy",
  "permissions-policy",
  "cross-origin-opener-policy",
  "cross-origin-resource-policy",
  "cache-control",
] as const;

function getProbeConfig(): { disabled: boolean; timeoutMs: number } {
  const flag = (process.env.LTS_PROBE_DISABLED ?? "").trim().toLowerCase();
  if (flag === "1" || flag === "true" || flag === "yes") {
    return { disabled: true, timeoutMs: 0 };
  }

  const rawTimeout = process.env.LTS_PROBE_TIMEOUT_MS;
  if (rawTimeout !== undefined && rawTimeout.trim() !== "") {
    const parsed = Number.parseInt(rawTimeout, 10);
    if (!Number.isFinite(parsed) || parsed <= 0) {
      return { disabled: true, timeoutMs: 0 };
    }
    return {
      disabled: false,
      timeoutMs: Math.min(MAX_PROBE_TIMEOUT_MS, Math.max(50, parsed)),
    };
  }

  return { disabled: false, timeoutMs: DEFAULT_PROBE_TIMEOUT_MS };
}

async function readBoundedText(response: Response, maxBytes: number): Promise<string> {
  if (!response.body) {
    const text = await response.text();
    const buf = Buffer.from(text, "utf8");
    return buf.subarray(0, maxBytes).toString("utf8");
  }

  const reader = response.body.getReader();
  const chunks: Uint8Array[] = [];
  let total = 0;
  let reachedEof = false;

  try {
    while (total < maxBytes) {
      const { done, value } = await reader.read();
      if (done || !value) {
        reachedEof = true;
        break;
      }
      const remaining = maxBytes - total;
      if (value.byteLength > remaining) {
        chunks.push(value.subarray(0, remaining));
        total += remaining;
        break;
      }
      chunks.push(value);
      total += value.byteLength;
    }
  } finally {
    if (!reachedEof) {
      await reader.cancel().catch(() => undefined);
    }
    reader.releaseLock();
  }

  return Buffer.concat(chunks, total).toString("utf8");
}

function extractTitle(html: string): string | null {
  const match = /<title[^>]*>([\s\S]*?)<\/title>/i.exec(html);
  if (!match || !match[1]) return null;
  const cleaned = match[1].replace(/\s+/g, " ").trim();
  return cleaned.length > 0 ? cleaned : null;
}

function isCloudflareOrInterstitial(html: string, title: string | null, status: number): boolean {
  if (status === 403 || status === 503 || status >= 500) {
    return true;
  }
  const lowerTitle = (title ?? "").toLowerCase();
  if (
    lowerTitle.includes("just a moment") ||
    lowerTitle.includes("attention required") ||
    lowerTitle.includes("access denied") ||
    lowerTitle.includes("cloudflare")
  ) {
    return true;
  }
  const lowerBody = html.slice(0, 4096).toLowerCase();
  if (
    lowerBody.includes("cf-chl") ||
    lowerBody.includes("/cdn-cgi/challenge-platform") ||
    lowerBody.includes("enable javascript and cookies to continue")
  ) {
    return true;
  }
  return false;
}

function extractProblemCountFromTitle(title: string): number | null {
  const match = /([0-9][0-9,]{2,})\s+open\s+math\s+problems/i.exec(title);
  if (!match || !match[1]) return null;
  const parsed = Number.parseInt(match[1].replace(/,/g, ""), 10);
  return Number.isSafeInteger(parsed) && parsed > 0 ? parsed : null;
}

interface RawFetchResult {
  ok: true;
  status: number;
  ttfbMs: number;
  headers: Headers;
  body: string;
}

interface RawFetchFailure {
  ok: false;
}

async function safePassiveGet(
  url: string,
  maxBytes: number,
  timeoutMs: number,
  fetcher: typeof fetch,
): Promise<RawFetchResult | RawFetchFailure> {
  if (!ALLOWED_PROBE_URLS.has(url) || !url.startsWith("https://")) {
    return { ok: false };
  }

  const controller = new AbortController();
  const timer = setTimeout(() => controller.abort(), timeoutMs);
  const startMs = Date.now();

  try {
    const response = await fetcher(url, {
      method: "GET",
      redirect: "error",
      signal: controller.signal,
      headers: {
        "User-Agent": PROBE_USER_AGENT,
        Accept: url.endsWith(".json")
          ? "application/json"
          : "text/html,application/xhtml+xml",
      },
    });
    const ttfbMs = Math.max(0, Date.now() - startMs);
    const body = await readBoundedText(response, maxBytes);
    return {
      ok: true,
      status: response.status,
      ttfbMs,
      headers: response.headers,
      body,
    };
  } catch {
    return { ok: false };
  } finally {
    clearTimeout(timer);
  }
}

function buildBaselineProbes(): {
  home: LiveProbeItem;
  countries: LiveProbeItem;
  archive: LiveProbeItem;
} {
  const baseline = getWebForensicsBaseline();
  const scorecard = getScorecardData();
  const ltsOrigin = baseline.origins.find((o) => o.target_origin === "https://lefttosolve.com");
  const countriesRoute = baseline.routes.find((r) => r.url === PROBE_URL_LTS_COUNTRIES);
  const homeRoute = baseline.routes.find((r) => r.url === PROBE_URL_LTS_HOME);

  const homeHtmlSignals = (homeRoute?.html_signals ?? null) as
    | { title_problem_count?: number | null }
    | null;
  const countriesHtmlSignals = (countriesRoute?.html_signals ?? null) as
    | { title_problem_count?: number | null }
    | null;

  const tier1Papers =
    typeof scorecard.othernes_summary.tier1_papers === "number"
      ? scorecard.othernes_summary.tier1_papers
      : 40;

  return {
    home: {
      target: PROBE_URL_LTS_HOME,
      freshness: "pinned_baseline",
      http_status: ltsOrigin?.http_status ?? 200,
      ttfb_ms: ltsOrigin?.ttfb_ms ?? 347,
      observed_title_count: homeHtmlSignals?.title_problem_count ?? 42404,
      paper_count: null,
    },
    countries: {
      target: PROBE_URL_LTS_COUNTRIES,
      freshness: "pinned_baseline",
      http_status: ltsOrigin?.countries_status ?? 404,
      ttfb_ms: typeof countriesRoute?.ttfb_ms === "number" ? countriesRoute.ttfb_ms : 2831,
      observed_title_count: countriesHtmlSignals?.title_problem_count ?? 54351,
      paper_count: null,
    },
    archive: {
      target: PROBE_URL_ARCHIVE_PAPERS,
      freshness: "pinned_baseline",
      http_status: 200,
      ttfb_ms: 0,
      observed_title_count: null,
      paper_count: tier1Papers,
    },
  };
}

function extractPaperCountFromJson(rawJson: string): number | null {
  try {
    const parsed: unknown = JSON.parse(rawJson);
    if (Array.isArray(parsed) && parsed.length > 0) {
      return parsed.length;
    }
    if (
      parsed &&
      typeof parsed === "object" &&
      "papers" in parsed &&
      Array.isArray((parsed as { papers: unknown }).papers)
    ) {
      const len = (parsed as { papers: unknown[] }).papers.length;
      return len > 0 ? len : null;
    }
    return null;
  } catch {
    return null;
  }
}

/**
 * Hybrid passive live delta poller across 3 allowlisted HTTPS endpoints.
 * Guaranteed to resolve without throwing and degrade cleanly to `pinned_baseline`.
 */
export async function pollLiveDelta(
  fetcher: typeof fetch = globalThis.fetch,
): Promise<LiveDeltaResponse> {
  const checkedUtc = new Date().toISOString();
  const base = buildBaselineProbes();
  const cfg = getProbeConfig();

  if (cfg.disabled) {
    return {
      checked_utc: checkedUtc,
      freshness: "pinned_baseline",
      probes: [base.home, base.countries, base.archive],
    };
  }

  const [homeRes, countriesRes, archiveRes] = await Promise.all([
    safePassiveGet(PROBE_URL_LTS_HOME, HTML_HOME_MAX_BYTES, cfg.timeoutMs, fetcher),
    safePassiveGet(PROBE_URL_LTS_COUNTRIES, HTML_COUNTRIES_MAX_BYTES, cfg.timeoutMs, fetcher),
    safePassiveGet(PROBE_URL_ARCHIVE_PAPERS, ARCHIVE_JSON_MAX_BYTES, cfg.timeoutMs, fetcher),
  ]);

  let homeProbe: LiveProbeItem = base.home;
  if (homeRes.ok && homeRes.status === 200) {
    const title = extractTitle(homeRes.body);
    if (title && !isCloudflareOrInterstitial(homeRes.body, title, homeRes.status)) {
      const count = extractProblemCountFromTitle(title);
      if (count !== null) {
        homeProbe = {
          target: PROBE_URL_LTS_HOME,
          freshness: "live",
          http_status: homeRes.status,
          ttfb_ms: homeRes.ttfbMs,
          observed_title_count: count,
          paper_count: null,
        };
      }
    }
  }

  let countriesProbe: LiveProbeItem = base.countries;
  if (countriesRes.ok && (countriesRes.status === 200 || countriesRes.status === 404)) {
    const title = extractTitle(countriesRes.body);
    if (title && !isCloudflareOrInterstitial(countriesRes.body, title, countriesRes.status)) {
      countriesProbe = {
        target: PROBE_URL_LTS_COUNTRIES,
        freshness: "live",
        http_status: countriesRes.status,
        ttfb_ms: countriesRes.ttfbMs,
        observed_title_count: extractProblemCountFromTitle(title),
        paper_count: null,
      };
    }
  }

  let archiveProbe: LiveProbeItem = base.archive;
  if (archiveRes.ok && archiveRes.status === 200) {
    const count = extractPaperCountFromJson(archiveRes.body);
    if (count !== null) {
      archiveProbe = {
        target: PROBE_URL_ARCHIVE_PAPERS,
        freshness: "live",
        http_status: archiveRes.status,
        ttfb_ms: archiveRes.ttfbMs,
        observed_title_count: null,
        paper_count: count,
      };
    }
  }

  const probes = [homeProbe, countriesProbe, archiveProbe];
  const allLive = probes.every((p) => p.freshness === "live");

  return {
    checked_utc: checkedUtc,
    freshness: allLive ? "live" : "pinned_baseline",
    probes,
  };
}

function buildRight2SolveSnapshot(checkedUtc: string): WebForensicsSnapshot {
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

/**
 * Merges live passive HTTP GET header/status probes for lefttosolve.com with
 * the SHA-256-pinned offline TLS/payload baseline and right2solve.com reference posture.
 */
export async function pollWebForensics(
  fetcher: typeof fetch = globalThis.fetch,
): Promise<WebForensicsResponse> {
  const checkedUtc = new Date().toISOString();
  const baseline = getWebForensicsBaseline();
  const cfg = getProbeConfig();

  const ltsBaseline = baseline.origins.find((o) => o.target_origin === "https://lefttosolve.com");
  const wikiBaseline = baseline.origins.find(
    (o) => o.target_origin === "https://wiki.lefttosolve.com",
  );

  const right2SolveOrigin = buildRight2SolveSnapshot(checkedUtc);

  let ltsSnapshot: WebForensicsSnapshot = ltsBaseline
    ? { ...ltsBaseline, freshness: "pinned_baseline" }
    : {
        target_origin: "https://lefttosolve.com",
        checked_utc: baseline.checked_utc,
        freshness: "pinned_baseline",
        http_status: 200,
        ttfb_ms: 347,
        tls_cipher: "TLSv1.3 TLS_AES_256_GCM_SHA384 (256-bit)",
        payload_bytes: 236625,
        headers: {},
        seo_flags: {},
        countries_status: 404,
      };

  let overallFreshness: "live" | "pinned_baseline" = "pinned_baseline";

  if (!cfg.disabled) {
    const [homeRes, countriesRes] = await Promise.all([
      safePassiveGet(PROBE_URL_LTS_HOME, HTML_HOME_MAX_BYTES, cfg.timeoutMs, fetcher),
      safePassiveGet(PROBE_URL_LTS_COUNTRIES, HTML_COUNTRIES_MAX_BYTES, cfg.timeoutMs, fetcher),
    ]);

    const homeValid =
      homeRes.ok &&
      homeRes.status === 200 &&
      (() => {
        const t = extractTitle(homeRes.body);
        return Boolean(t && !isCloudflareOrInterstitial(homeRes.body, t, homeRes.status));
      })();

    const countriesValid =
      countriesRes.ok &&
      (countriesRes.status === 200 || countriesRes.status === 404) &&
      (() => {
        const t = extractTitle(countriesRes.body);
        return Boolean(t && !isCloudflareOrInterstitial(countriesRes.body, t, countriesRes.status));
      })();

    if (homeValid && countriesValid && homeRes.ok && countriesRes.ok) {
      const mergedHeaders: Record<string, string | null> = {};
      for (const key of CAPTURED_HEADER_KEYS) {
        mergedHeaders[key] = homeRes.headers.get(key);
      }
      const csp = (mergedHeaders["content-security-policy"] ?? "").toLowerCase();
      const lowerHtml = homeRes.body.toLowerCase();

      ltsSnapshot = {
        target_origin: "https://lefttosolve.com",
        checked_utc: checkedUtc,
        freshness: "live",
        http_status: homeRes.status,
        ttfb_ms: homeRes.ttfbMs,
        tls_cipher: ltsBaseline?.tls_cipher ?? null,
        payload_bytes: ltsBaseline?.payload_bytes ?? null,
        headers: mergedHeaders,
        seo_flags: {
          canonical: lowerHtml.includes('rel="canonical"') || lowerHtml.includes("rel='canonical'"),
          json_ld: lowerHtml.includes("application/ld+json"),
          security_txt: ltsBaseline?.seo_flags.security_txt ?? false,
          robots_txt: ltsBaseline?.seo_flags.robots_txt ?? true,
          lang_en: /<html[^>]*lang=["']en/i.test(homeRes.body),
          skip_link: lowerHtml.includes("#main") || lowerHtml.includes("skip"),
          csp_has_default_or_script_src:
            csp.includes("default-src") || csp.includes("script-src"),
        },
        countries_status: countriesRes.status,
      };
      overallFreshness = "live";
    }
  }

  const origins: WebForensicsSnapshot[] = [right2SolveOrigin, ltsSnapshot];
  if (wikiBaseline) {
    origins.push(wikiBaseline);
  }

  // Compact route summary keeping /api/web-forensics comfortably under 25 KB
  const compactRoutes = baseline.routes.map((r) => ({
    url: r.url,
    path: r.path,
    origin: r.origin,
    http_status: r.http_status,
    ttfb_ms: r.ttfb_ms,
    total_ms: r.total_ms,
    payload_bytes: r.payload_bytes,
    content_type: r.content_type,
  }));

  return {
    checked_utc: checkedUtc,
    freshness: overallFreshness,
    origins,
    routes: compactRoutes,
  };
}
