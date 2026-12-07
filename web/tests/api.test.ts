// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { gzipSync } from "node:zlib";
import { NextRequest } from "next/server";
import { afterEach, describe, expect, it, vi } from "vitest";
import nextConfig from "../next.config";
import { GET as getAudit } from "@/app/api/audit/route";
import { GET as getErrata } from "@/app/api/errata/route";
import { GET as getExplorer } from "@/app/api/explorer/route";
import { GET as getHealth } from "@/app/api/health/route";
import { GET as getLiveDelta } from "@/app/api/live-delta/route";
import { GET as getScorecard } from "@/app/api/scorecard/route";
import { GET as getSolvers } from "@/app/api/solvers/route";
import { GET as getWebForensics } from "@/app/api/web-forensics/route";
import { EXPECTED_DATASET_SHA256 } from "@/lib/data-loader";
import { pollLiveDelta, pollWebForensics } from "@/lib/live-poller";
import {
  AuditResponseSchema,
  EntityMetricsSchema,
  ErrorResponseSchema,
  ExplorerResponseSchema,
  HealthResponseSchema,
  LiveDeltaResponseSchema,
  LtsErrataResponseSchema,
  ScorecardResponseSchema,
  SolversResponseSchema,
  WebForensicsResponseSchema,
} from "@/lib/schemas";
import { VOICE_COPY } from "@/lib/voice";

function makeRequest(path: string): NextRequest {
  return new NextRequest(`https://right2solve.com${path}`, { method: "GET" });
}

describe("Backend API Contracts, Byte Budgets, Failure Injection & Security Hardening", () => {
  afterEach(() => {
    delete process.env.LTS_PROBE_DISABLED;
    delete process.env.LTS_PROBE_TIMEOUT_MS;
    vi.restoreAllMocks();
  });

  it("GET /api/health returns HTTP 200, valid schema, genuine SHA-256 verification, and < 1 KB", async () => {
    const res = await getHealth();
    const raw = await res.text();
    expect(res.status).toBe(200);
    expect(Buffer.byteLength(raw, "utf8")).toBeLessThan(1024);
    expect(res.headers.get("cache-control")).toContain("no-store");
    expect(res.headers.get("content-type")).toContain("application/json");
    expect(res.headers.get("x-frame-options")).toBe("DENY");

    const rootVersion = readFileSync(
      resolve(import.meta.dirname, "../../VERSION"),
      "utf8",
    ).trim();
    const parsed = HealthResponseSchema.parse(JSON.parse(raw));
    expect(parsed.status).toBe("ok");
    expect(parsed.dataset_sha256_ok).toBe(true);
    expect(parsed.version).toBe(rootVersion);
    expect(parsed.uptime_s).toBeGreaterThanOrEqual(0);

    // Verify embedded SHA-256 manifest matches repo root data/MANIFEST.sha256 verbatim
    const manifestPath = resolve(import.meta.dirname, "../../data/MANIFEST.sha256");
    const lines = readFileSync(manifestPath, "utf8")
      .split(/\r?\n/)
      .map((l) => l.trim())
      .filter(Boolean);
    expect(lines).toHaveLength(6);
    for (const line of lines) {
      const [digest, filename] = line.split(/\s+/);
      expect(EXPECTED_DATASET_SHA256[filename!]).toBe(digest);
    }
  });

  it("GET /api/scorecard returns HTTP 200, valid schema, < 45 KB, and supports dynamic weight recomputation", async () => {
    const res = await getScorecard(makeRequest("/api/scorecard"));
    const raw = await res.text();
    expect(res.status).toBe(200);
    expect(Buffer.byteLength(raw, "utf8")).toBeLessThan(45 * 1024);

    const parsed = ScorecardResponseSchema.parse(JSON.parse(raw));
    expect(parsed.entities).toHaveLength(15);
    expect(parsed.scores).toHaveLength(15);
    expect(parsed.scores[0]?.entity_id).toBe("othernes");
    expect(parsed.scores[0]?.ormec1000).toBe(83325);
    expect(parsed.benchmarks).toHaveLength(32);
    expect(parsed.benchmarks.filter((b) => b.outcome === "win")).toHaveLength(25);
    expect(parsed.benchmarks.filter((b) => b.outcome === "parity")).toHaveLength(3);
    expect(parsed.benchmarks.filter((b) => b.outcome === "honest_loss")).toHaveLength(4);

    // Negative EntityMetricsSchema guard: flagged_bogus cannot exceed reviewed_total
    const invalidMetrics = { ...parsed.entities[0]!, reviewed_total: 5, flagged_bogus: 6 };
    const invalidResult = EntityMetricsSchema.safeParse(invalidMetrics);
    expect(invalidResult.success).toBe(false);
    if (!invalidResult.success) {
      expect(
        invalidResult.error.issues.some((i) =>
          i.message.includes("flagged_bogus cannot exceed reviewed_total"),
        ),
      ).toBe(true);
    }

    const pureRctiRes = await getScorecard(
      makeRequest("/api/scorecard?wA=0&wF=0&wR=0&wC=100"),
    );
    expect(pureRctiRes.status).toBe(200);
    const pureRcti = ScorecardResponseSchema.parse(await pureRctiRes.json());
    expect(pureRcti.scores[0]?.entity_id).toBe("jleguina");
    expect(pureRcti.scores[0]?.ormec1000).toBe(71900);
  });

  it("GET /api/solvers meets < 25 KB/page table budget and < 45 KB gzipped scatter budget", async () => {
    const pageRes = await getSolvers(makeRequest("/api/solvers?page=1&limit=50"));
    const pageRaw = await pageRes.text();
    expect(pageRes.status).toBe(200);
    expect(Buffer.byteLength(pageRaw, "utf8")).toBeLessThan(25 * 1024);
    const pageParsed = SolversResponseSchema.parse(JSON.parse(pageRaw));
    expect(pageParsed.view).toBe("table");
    expect(pageParsed.total).toBe(1237);
    expect(pageParsed.rows).toHaveLength(50);

    const maxPageRes = await getSolvers(makeRequest("/api/solvers?page=1&limit=100"));
    const maxPageRaw = await maxPageRes.text();
    expect(maxPageRes.status).toBe(200);
    expect(Buffer.byteLength(maxPageRaw, "utf8")).toBeLessThan(25 * 1024);

    const scatterRes = await getSolvers(makeRequest("/api/solvers?view=scatter"));
    const scatterRaw = await scatterRes.text();
    expect(scatterRes.status).toBe(200);
    const gzBytes = gzipSync(Buffer.from(scatterRaw, "utf8"), { level: 9 }).byteLength;
    expect(gzBytes).toBeLessThan(45 * 1024);
    const scatterParsed = SolversResponseSchema.parse(JSON.parse(scatterRaw));
    expect(scatterParsed.view).toBe("scatter");
    expect(scatterParsed.rows).toHaveLength(1237);

    // Search + sort + dir alias
    const sortedRes = await getSolvers(
      makeRequest("/api/solvers?sort=confirmed_research&dir=desc&limit=5"),
    );
    expect(sortedRes.status).toBe(200);
    const sorted = SolversResponseSchema.parse(await sortedRes.json());
    expect(sorted.rows[0]?.confirmed_research).toBe(4);
  });

  it("GET /api/audit returns 52 findings < 55 KB and filters cleanly by domain, r7_class/class, severity, and spaced q", async () => {
    const res = await getAudit(makeRequest("/api/audit"));
    const raw = await res.text();
    expect(res.status).toBe(200);
    expect(Buffer.byteLength(raw, "utf8")).toBeLessThan(55 * 1024);

    const parsed = AuditResponseSchema.parse(JSON.parse(raw));
    expect(parsed.total).toBe(52);
    expect(parsed.findings).toHaveLength(52);

    const cyberRes = await getAudit(makeRequest("/api/audit?domain=cyber_web&r7_class=hole"));
    expect(cyberRes.status).toBe(200);
    const cyber = AuditResponseSchema.parse(await cyberRes.json());
    expect(cyber.total).toBe(2);
    expect(cyber.findings.every((f) => f.domain === "cyber_web" && f.r7_class === "hole")).toBe(
      true,
    );

    const spacedRuleR7Res = await getAudit(makeRequest("/api/audit?q=Rule%20R7"));
    expect(spacedRuleR7Res.status).toBe(200);
    AuditResponseSchema.parse(await spacedRuleR7Res.json());

    const spacedMatchRes = await getAudit(makeRequest("/api/audit?q=Hard%20Rule%20R2"));
    expect(spacedMatchRes.status).toBe(200);
    const spacedMatch = AuditResponseSchema.parse(await spacedMatchRes.json());
    expect(spacedMatch.total).toBeGreaterThan(0);

    const aliasRes = await getAudit(makeRequest("/api/audit?class=hole"));
    expect(aliasRes.status).toBe(200);
    expect(AuditResponseSchema.parse(await aliasRes.json()).total).toBe(6);

    const conflictRes = await getAudit(makeRequest("/api/audit?class=bug&r7_class=hole"));
    expect(conflictRes.status).toBe(400);

    const asymConflict1 = await getAudit(makeRequest("/api/audit?class=bug&r7_class=all"));
    expect(asymConflict1.status).toBe(400);
    expect(ErrorResponseSchema.parse(await asymConflict1.json()).code).toBe("BAD_QUERY_PARAM");

    const asymConflict2 = await getAudit(makeRequest("/api/audit?class=all&r7_class=bug"));
    expect(asymConflict2.status).toBe(400);
    expect(ErrorResponseSchema.parse(await asymConflict2.json()).code).toBe("BAD_QUERY_PARAM");

    const matchingBoth = await getAudit(makeRequest("/api/audit?class=bug&r7_class=bug"));
    expect(matchingBoth.status).toBe(200);
    expect(AuditResponseSchema.parse(await matchingBoth.json()).total).toBe(5);

    const sevRes = await getAudit(makeRequest("/api/audit?severity=critical"));
    expect(sevRes.status).toBe(200);
    const sev = AuditResponseSchema.parse(await sevRes.json());
    expect(sev.findings.length).toBeGreaterThan(0);
    expect(sev.findings.every((f) => f.severity === "critical")).toBe(true);
  });

  it("GET /api/explorer returns corpus metadata < 65 KB and filters by tier and spaced q", async () => {
    const res = await getExplorer(makeRequest("/api/explorer"));
    const raw = await res.text();
    expect(res.status).toBe(200);
    expect(Buffer.byteLength(raw, "utf8")).toBeLessThan(65 * 1024);

    const parsed = ExplorerResponseSchema.parse(JSON.parse(raw));
    expect(parsed.papers).toHaveLength(57);
    expect(parsed.bridges).toHaveLength(4);

    const tier1Res = await getExplorer(makeRequest("/api/explorer?tier=tier1"));
    const tier1 = ExplorerResponseSchema.parse(await tier1Res.json());
    expect(tier1.papers).toHaveLength(40);

    const bridgesRes = await getExplorer(makeRequest("/api/explorer?tier=bridges"));
    const bridges = ExplorerResponseSchema.parse(await bridgesRes.json());
    expect(bridges.papers).toHaveLength(0);
    expect(bridges.bridges).toHaveLength(4);

    const spacedRes = await getExplorer(makeRequest("/api/explorer?q=Yang%20Baxter"));
    expect(spacedRes.status).toBe(200);
  });

  it("GET /api/errata returns 43 live @0thernes non-PR issues & 16 monographs < 45 KB and filters cleanly", async () => {
    const res = await getErrata(makeRequest("/api/errata"));
    const raw = await res.text();
    expect(res.status).toBe(200);
    expect(Buffer.byteLength(raw, "utf8")).toBeLessThan(45 * 1024);

    const parsed = LtsErrataResponseSchema.parse(JSON.parse(raw));
    expect(parsed.handle).toBe("0thernes");
    expect(parsed.summary.total_issues).toBe(43);
    expect(parsed.summary.pull_requests_submitted).toBe(0);
    expect(parsed.summary.frozen_monographs).toBe(16);
    expect(parsed.issues).toHaveLength(43);
    expect(parsed.monographs).toHaveLength(16);

    const loopholeRes = await getErrata(makeRequest("/api/errata?category=loophole"));
    expect(loopholeRes.status).toBe(200);
    const loopholes = LtsErrataResponseSchema.parse(await loopholeRes.json());
    expect(loopholes.summary.total_issues).toBe(11);
    expect(loopholes.issues.every((i) => i.category === "loophole")).toBe(true);

    const qRes = await getErrata(makeRequest("/api/errata?q=mo-474314"));
    expect(qRes.status).toBe(200);
    const qParsed = LtsErrataResponseSchema.parse(await qRes.json());
    expect(qParsed.summary.total_issues).toBe(1);
    expect(qParsed.issues[0]?.number).toBe(221676);

    const badErrata = await getErrata(
      makeRequest("/api/errata?category=../../etc&q=<script>alert(1)</script>"),
    );
    const badRaw = await badErrata.text();
    expect(badErrata.status).toBe(400);
    expect(ErrorResponseSchema.parse(JSON.parse(badRaw)).code).toBe("BAD_QUERY_PARAM");
    expect(badRaw).not.toContain("<script>");
    expect(badRaw).not.toContain("../");
  });

  it("Review Focus #1: failure injection (AbortError, HTTP 500, HTTP 403 Cloudflare HTML, truncated body) degrades gracefully to pinned_baseline HTTP 200", async () => {
    const failureModes: Array<[string, typeof fetch]> = [
      [
        "AbortError timeout",
        vi.fn(async () => {
          throw new DOMException("The operation was aborted due to timeout", "AbortError");
        }) as unknown as typeof fetch,
      ],
      [
        "HTTP 500 upstream error",
        vi.fn(async () => new Response("Internal Server Error", { status: 500 })) as unknown as typeof fetch,
      ],
      [
        "HTTP 403 Cloudflare challenge HTML",
        vi.fn(
          async () =>
            new Response(
              "<!doctype html><html><head><title>Just a moment...</title></head><body>Enable JavaScript and cookies to continue (cf-chl)</body></html>",
              { status: 403, headers: { "content-type": "text/html; charset=utf-8" } },
            ),
        ) as unknown as typeof fetch,
      ],
      [
        "Truncated HTML without <title>",
        vi.fn(
          async () =>
            new Response("<!doctype html><html lang='en'><head><meta charset='utf-8'>", {
              status: 200,
              headers: { "content-type": "text/html; charset=utf-8" },
            }),
        ) as unknown as typeof fetch,
      ],
    ];

    for (const [label, mockFetch] of failureModes) {
      expect(label.length).toBeGreaterThan(0);
      const delta = await pollLiveDelta(mockFetch);
      const parsedDelta = LiveDeltaResponseSchema.parse(delta);
      expect(parsedDelta.freshness).toBe("pinned_baseline");
      expect(parsedDelta.probes.every((p) => p.freshness === "pinned_baseline")).toBe(true);
      expect(Buffer.byteLength(JSON.stringify(parsedDelta), "utf8")).toBeLessThan(15 * 1024);

      const forensics = await pollWebForensics(mockFetch);
      const parsedForensics = WebForensicsResponseSchema.parse(forensics);
      expect(parsedForensics.freshness).toBe("pinned_baseline");
      const ltsOrigin = parsedForensics.origins.find(
        (o) => o.target_origin === "https://lefttosolve.com",
      );
      expect(ltsOrigin?.freshness).toBe("pinned_baseline");
      expect(Buffer.byteLength(JSON.stringify(parsedForensics), "utf8")).toBeLessThan(25 * 1024);
    }
  });

  it("supports LTS_PROBE_DISABLED=1 kill switch without invoking network fetch on /api/live-delta and /api/web-forensics", async () => {
    process.env.LTS_PROBE_DISABLED = "1";
    const spyFetch = vi.fn(async () => {
      throw new Error("Should not be called when LTS_PROBE_DISABLED=1");
    }) as unknown as typeof fetch;

    const deltaDirect = await pollLiveDelta(spyFetch);
    expect(spyFetch).not.toHaveBeenCalled();
    expect(LiveDeltaResponseSchema.parse(deltaDirect).freshness).toBe("pinned_baseline");

    const forensicsDirect = await pollWebForensics(spyFetch);
    expect(spyFetch).not.toHaveBeenCalled();
    expect(WebForensicsResponseSchema.parse(forensicsDirect).freshness).toBe("pinned_baseline");

    const deltaRes = await getLiveDelta();
    const deltaRaw = await deltaRes.text();
    expect(deltaRes.status).toBe(200);
    expect(Buffer.byteLength(deltaRaw, "utf8")).toBeLessThan(15 * 1024);
    expect(LiveDeltaResponseSchema.parse(JSON.parse(deltaRaw)).freshness).toBe("pinned_baseline");

    const wfRes = await getWebForensics();
    const wfRaw = await wfRes.text();
    expect(wfRes.status).toBe(200);
    expect(Buffer.byteLength(wfRaw, "utf8")).toBeLessThan(25 * 1024);
    expect(WebForensicsResponseSchema.parse(JSON.parse(wfRaw)).freshness).toBe("pinned_baseline");
  });

  it("parses valid live responses cleanly into freshness='live'", async () => {
    const liveMock = vi.fn(async (input: string | URL | Request) => {
      const url = typeof input === "string" ? input : input instanceof URL ? input.href : input.url;
      if (url === "https://lefttosolve.com/") {
        return new Response(
          "<!doctype html><html lang='en'><head><title>Left to Solve: 42,672 open math problems, attacked by AI agents</title></head><body><a href='#main'>Skip</a></body></html>",
          {
            status: 200,
            headers: {
              "content-type": "text/html; charset=utf-8",
              "content-security-policy": "frame-ancestors 'self'",
              "strict-transport-security": "max-age=31536000; includeSubDomains",
              "x-frame-options": "SAMEORIGIN",
              "x-content-type-options": "nosniff",
              "referrer-policy": "strict-origin-when-cross-origin",
            },
          },
        );
      }
      if (url === "https://lefttosolve.com/countries") {
        return new Response(
          "<!doctype html><html lang='en'><head><title>Left to Solve: 54,351 open math problems</title></head><body>404</body></html>",
          { status: 404, headers: { "content-type": "text/html; charset=utf-8" } },
        );
      }
      if (url.includes("PAPERS.json")) {
        const papers = Array.from({ length: 40 }, (_, i) => ({ id: `0TH-2026-${i + 1}` }));
        return new Response(JSON.stringify(papers), {
          status: 200,
          headers: { "content-type": "application/json" },
        });
      }
      return new Response("Not Found", { status: 404 });
    }) as unknown as typeof fetch;

    const delta = LiveDeltaResponseSchema.parse(await pollLiveDelta(liveMock));
    expect(delta.freshness).toBe("live");
    expect(delta.probes.find((p) => p.target === "https://lefttosolve.com/")?.observed_title_count).toBe(
      42672,
    );
    expect(delta.probes.find((p) => p.target === "https://lefttosolve.com/countries")?.http_status).toBe(
      404,
    );
    expect(delta.probes.find((p) => p.target.includes("PAPERS.json"))?.paper_count).toBe(40);

    const wf = WebForensicsResponseSchema.parse(await pollWebForensics(liveMock));
    expect(wf.freshness).toBe("live");
    const lts = wf.origins.find((o) => o.target_origin === "https://lefttosolve.com");
    expect(lts?.freshness).toBe("live");
    expect(lts?.countries_status).toBe(404);
  });

  it("Review Focus #2: adversarial & out-of-range query params return HTTP 400 Zod error JSON with zero reflection", async () => {
    const auditCases = [
      "/api/audit?r7_class=../../etc/passwd&domain=DROP",
      "/api/audit?class=<script>alert(1)</script>",
      "/api/audit?q=../../etc/passwd",
      "/api/audit?q=<script>alert(1)</script>",
      "/api/audit?q=foo..bar",
      "/api/audit?severity=extreme",
    ];
    for (const url of auditCases) {
      const res = await getAudit(makeRequest(url));
      const raw = await res.text();
      expect(res.status).toBe(400);
      const err = ErrorResponseSchema.parse(JSON.parse(raw));
      expect(err.code).toBe("BAD_QUERY_PARAM");
      expect(raw).not.toContain("../");
      expect(raw).not.toContain("passwd");
      expect(raw).not.toContain("<script>");
      expect(raw).not.toContain("DROP");
    }

    const solverCases = [
      "/api/solvers?page=-5&limit=999999",
      "/api/solvers?limit=101",
      "/api/solvers?sort=DROP_TABLE",
      "/api/solvers?q=<img src=x onerror=alert(1)>",
      "/api/solvers?q=../../etc/passwd",
    ];
    for (const url of solverCases) {
      const res = await getSolvers(makeRequest(url));
      const raw = await res.text();
      expect(res.status).toBe(400);
      const err = ErrorResponseSchema.parse(JSON.parse(raw));
      expect(err.code).toBe("BAD_QUERY_PARAM");
      expect(raw).not.toContain("<img");
      expect(raw).not.toContain("passwd");
      expect(raw).not.toContain("DROP_TABLE");
    }

    const scorecardBad = await getScorecard(makeRequest("/api/scorecard?wA=-1&wF=500"));
    expect(scorecardBad.status).toBe(400);
    expect(ErrorResponseSchema.parse(await scorecardBad.json()).code).toBe("BAD_QUERY_PARAM");

    const explorerBad = await getExplorer(
      makeRequest("/api/explorer?tier=../../etc&q=<svg/onload=1>"),
    );
    const explorerBadRaw = await explorerBad.text();
    expect(explorerBad.status).toBe(400);
    expect(ErrorResponseSchema.parse(JSON.parse(explorerBadRaw)).code).toBe("BAD_QUERY_PARAM");
    expect(explorerBadRaw).not.toContain("<svg");
  });

  it("exports Grade A+ HTTP security headers on all routes in next.config.ts with zero unsafe-eval", async () => {
    expect(nextConfig.poweredByHeader).toBe(false);
    expect(typeof nextConfig.headers).toBe("function");

    const rules = await nextConfig.headers!();
    const globalRule = rules.find((r) => r.source === "/(.*)");
    expect(globalRule).toBeDefined();

    const byKey = new Map(
      globalRule!.headers.map((h) => [h.key.toLowerCase(), h.value]),
    );

    const hsts = byKey.get("strict-transport-security") ?? "";
    expect(hsts).toContain("max-age=63072000");
    expect(hsts).toContain("includeSubDomains");
    expect(hsts).toContain("preload");

    const csp = byKey.get("content-security-policy") ?? "";
    expect(csp).toContain("default-src 'self'");
    expect(csp).toContain("object-src 'none'");
    expect(csp).toContain("base-uri 'self'");
    expect(csp).toContain("frame-ancestors 'none'");
    expect(csp).toContain("form-action 'none'");
    expect(csp).toContain("img-src 'self' data: blob:");
    expect(csp).toContain("font-src 'self'");
    expect(csp).toContain("connect-src 'self'");
    expect(csp).toContain("worker-src 'self' blob:");
    expect(csp).toContain("upgrade-insecure-requests");
    expect(csp).not.toContain("unsafe-eval");

    expect(byKey.get("x-frame-options")).toBe("DENY");
    expect(byKey.get("x-content-type-options")).toBe("nosniff");
    expect(byKey.get("referrer-policy")).toBe("strict-origin-when-cross-origin");
    expect(byKey.get("permissions-policy")).toContain("camera=()");
    expect(byKey.get("permissions-policy")).toContain("microphone=()");
    expect(byKey.get("permissions-policy")).toContain("geolocation=()");
    expect(byKey.get("permissions-policy")).not.toContain("interest-cohort");
    expect(byKey.get("permissions-policy")).not.toContain("browsing-topics");
    expect(byKey.get("cross-origin-opener-policy")).toBe("same-origin");
    expect(byKey.get("cross-origin-resource-policy")).toBe("same-origin");
    expect(byKey.get("x-dns-prefetch-control")).toBe("off");
  });

  it("keeps web/src/data/axioms-verbatim.txt byte-identical to lean/AXIOMS_VERBATIM.txt with zero Classical.choice", () => {
    const leanAxiomsPath = resolve(import.meta.dirname, "../../lean/AXIOMS_VERBATIM.txt");
    const webAxiomsPath = resolve(import.meta.dirname, "../src/data/axioms-verbatim.txt");
    const leanRaw = readFileSync(leanAxiomsPath, "utf8");
    const webRaw = readFileSync(webAxiomsPath, "utf8");
    expect(webRaw).toBe(leanRaw);
    const lines = webRaw
      .split(/\r?\n/)
      .map((l) => l.trim())
      .filter(Boolean);
    expect(lines).toHaveLength(48);
    expect(webRaw).not.toContain("Classical.choice");
    expect(webRaw).not.toContain("sorryAx");
  });

  it("keeps Dual-Voice copy registers distinct while preserving identical epistemic boundaries", () => {
    expect(VOICE_COPY.arena.hero.eyebrow).not.toBe(VOICE_COPY.referee.hero.eyebrow);
    expect(VOICE_COPY.arena.honestBoundaries.grandProblemsRetired).toBe("0 / 2,000");
    expect(VOICE_COPY.referee.honestBoundaries.grandProblemsRetired).toBe("0 / 2,000");
    expect(VOICE_COPY.arena.honestBoundaries.peerReviewNotice).toBe(
      VOICE_COPY.referee.honestBoundaries.peerReviewNotice,
    );
    expect(VOICE_COPY.arena.honestBoundaries.ltsWins).toEqual(
      VOICE_COPY.referee.honestBoundaries.ltsWins,
    );

    // Verified simplex vector count (154,751, never stale 104,091)
    const arenaBlob = JSON.stringify(VOICE_COPY.arena);
    const refereeBlob = JSON.stringify(VOICE_COPY.referee);
    const llmsFullPath = resolve(import.meta.dirname, "../public/llms-full.txt");
    const llmsFullText = readFileSync(llmsFullPath, "utf8");
    for (const text of [arenaBlob, refereeBlob, llmsFullText]) {
      expect(text).toContain("154,751");
      expect(text).not.toContain("104,091");
    }
  });

  it("cancels multi-chunk response streams cleanly when reaching exact maxBytes boundary", async () => {
    const cancelSpy = vi.fn();
    let homeChunksPulled = 0;

    const makeExactBoundaryStream = (totalChunks: number) =>
      new ReadableStream<Uint8Array>(
        {
          pull(controller) {
            if (homeChunksPulled >= totalChunks) {
              controller.close();
              return;
            }
            homeChunksPulled += 1;
            const chunk = new Uint8Array(16 * 1024).fill(0x61); // 16 KB of 'a'
            if (homeChunksPulled === 1) {
              const prefix = new TextEncoder().encode(
                "<!doctype html><html><head><title>Left to Solve: 42,672 open math problems</title></head><body>",
              );
              chunk.set(prefix, 0);
            }
            controller.enqueue(chunk);
          },
          cancel() {
            cancelSpy();
          },
        },
        { highWaterMark: 0 },
      );

    const streamMock = vi.fn(async (input: string | URL | Request) => {
      const url = typeof input === "string" ? input : input instanceof URL ? input.href : input.url;
      if (url === "https://lefttosolve.com/") {
        // 10 x 16 KB = 160 KB; loop hits exact 4 x 16 KB = 64 KB boundary without reading chunk 5
        return new Response(makeExactBoundaryStream(10), {
          status: 200,
          headers: { "content-type": "text/html; charset=utf-8" },
        });
      }
      if (url === "https://lefttosolve.com/countries") {
        return new Response(
          "<html><head><title>Left to Solve: 54,351 open math problems</title></head></html>",
          { status: 404, headers: { "content-type": "text/html; charset=utf-8" } },
        );
      }
      return new Response(JSON.stringify(Array.from({ length: 40 }, (_, i) => ({ id: i }))), {
        status: 200,
        headers: { "content-type": "application/json" },
      });
    }) as unknown as typeof fetch;

    const delta = LiveDeltaResponseSchema.parse(await pollLiveDelta(streamMock));
    expect(delta.freshness).toBe("live");
    expect(homeChunksPulled).toBe(4);
    expect(cancelSpy).toHaveBeenCalledTimes(1);
  });
});
