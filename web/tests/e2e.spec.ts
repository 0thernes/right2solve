// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import { mkdirSync } from "node:fs";
import { resolve } from "node:path";
import { expect, test, type Page } from "@playwright/test";

const PAGE_ROUTES = [
  "/",
  "/scorecard",
  "/audit",
  "/explorer",
  "/forensics",
  "/paper",
  "/verify",
] as const;

const DISCOVERY_AND_API_ENDPOINTS = [
  "/.well-known/security.txt",
  "/robots.txt",
  "/sitemap.xml",
  "/llms.txt",
  "/llms-full.txt",
  "/openapi.json",
  "/api/health",
  "/api/scorecard",
  "/api/solvers",
  "/api/audit",
  "/api/explorer",
  "/api/live-delta",
  "/api/web-forensics",
] as const;

const VISUAL_DIR = resolve(process.cwd(), "test-results", "visual");

interface RuntimeMonitors {
  readonly consoleErrors: string[];
  readonly consolePolicyWarnings: string[];
  readonly pageErrors: string[];
  readonly cspViolations: string[];
}

function attachMonitors(page: Page): RuntimeMonitors {
  const consoleErrors: string[] = [];
  const consolePolicyWarnings: string[] = [];
  const pageErrors: string[] = [];
  const cspViolations: string[] = [];

  page.on("console", (msg) => {
    const type = msg.type();
    const text = msg.text();
    if (type === "error") {
      consoleErrors.push(text);
    }
    if (
      text.includes("Content Security Policy") ||
      text.includes("Refused to ") ||
      text.includes("violates the following Content Security Policy")
    ) {
      cspViolations.push(text);
    }
    if (
      type === "warning" &&
      (text.includes("Permissions-Policy") || text.includes("interest-cohort"))
    ) {
      consolePolicyWarnings.push(text);
    }
  });

  page.on("pageerror", (err) => {
    pageErrors.push(err.message);
  });

  return { consoleErrors, consolePolicyWarnings, pageErrors, cspViolations };
}

test.describe("right2solve E2E Verification Suite", () => {
  test("Desktop: all 7 routes, discovery & API endpoints return HTTP 200 with 0 broken links, 0 console/CSP errors, unique SEO metadata, and zero LLC assertions", async ({
    page,
    request,
  }, testInfo) => {
    test.skip(testInfo.project.name !== "desktop-chromium", "Desktop crawl runs once in desktop-chromium");

    const monitors = attachMonitors(page);
    const seenTitles = new Set<string>();
    const discoveredInternalLinks = new Set<string>();

    for (const route of PAGE_ROUTES) {
      const response = await page.goto(route, { waitUntil: "load" });
      expect(response, `Expected response for ${route}`).not.toBeNull();
      expect(response?.status(), `HTTP status for ${route}`).toBe(200);
      await expect(page.locator("h1").first()).toBeVisible();

      // Unique SEO title, description, canonical, and single H1
      const title = await page.title();
      expect(title.length, `Non-empty <title> on ${route}`).toBeGreaterThan(10);
      expect(seenTitles.has(title), `Duplicate <title> on ${route}: ${title}`).toBe(false);
      seenTitles.add(title);

      const description = await page
        .locator('meta[name="description"]')
        .first()
        .getAttribute("content");
      expect(description?.length ?? 0, `Meta description on ${route}`).toBeGreaterThan(40);

      const canonical = await page.locator('link[rel="canonical"]').first().getAttribute("href");
      expect(canonical, `Canonical link on ${route}`).toBeTruthy();

      const h1Count = await page.locator("h1").count();
      expect(h1Count, `Exactly one <h1> on ${route}`).toBe(1);

      // Zero unformed LLC entity claims anywhere in rendered DOM
      const bodyText = await page.locator("body").innerText();
      expect(bodyText, `Zero unformed LLC string on ${route}`).not.toMatch(/0thernes\s+LLC/i);

      // Collect every internal href on this page
      const hrefs = await page.locator('a[href^="/"]').evaluateAll((anchors) =>
        anchors
          .map((a) => a.getAttribute("href"))
          .filter((h): h is string => Boolean(h && h.startsWith("/") && !h.startsWith("//"))),
      );
      for (const href of hrefs) {
        const cleanPath = href.split("#")[0] || "/";
        discoveredInternalLinks.add(cleanPath);
      }
    }

    // Verify every discovered internal link returns HTTP 200 (zero 404s)
    expect(discoveredInternalLinks.size).toBeGreaterThanOrEqual(PAGE_ROUTES.length);
    for (const linkPath of discoveredInternalLinks) {
      const res = await request.get(linkPath);
      expect(res.status(), `Internal link ${linkPath} returned ${res.status()}`).toBe(200);
    }

    // Verify all machine-discovery and API endpoints return HTTP 200
    for (const endpoint of DISCOVERY_AND_API_ENDPOINTS) {
      const res = await request.get(endpoint);
      expect(res.status(), `Endpoint ${endpoint} returned ${res.status()}`).toBe(200);
      if (endpoint === "/api/health") {
        const health = (await res.json()) as { status: string; dataset_sha256_ok: boolean };
        expect(health.status).toBe("ok");
        expect(health.dataset_sha256_ok).toBe(true);
      }
    }

    // Zero console errors, zero page errors, zero CSP violations, zero Permissions-Policy warnings
    expect(monitors.consoleErrors, `Console errors: ${monitors.consoleErrors.join(" | ")}`).toEqual(
      [],
    );
    expect(monitors.pageErrors, `Page errors: ${monitors.pageErrors.join(" | ")}`).toEqual([]);
    expect(
      monitors.cspViolations,
      `CSP violations: ${monitors.cspViolations.join(" | ")}`,
    ).toEqual([]);
    expect(
      monitors.consolePolicyWarnings,
      `Permissions-Policy warnings: ${monitors.consolePolicyWarnings.join(" | ")}`,
    ).toEqual([]);
  });

  test("Desktop: Grade A+ HTTP security headers enforced on all 7 page routes (zero unsafe-eval)", async ({
    request,
  }, testInfo) => {
    test.skip(testInfo.project.name !== "desktop-chromium", "Header audit runs once in desktop-chromium");

    for (const route of PAGE_ROUTES) {
      const res = await request.get(route);
      expect(res.status(), `Route ${route}`).toBe(200);
      const headers = res.headers();

      const hsts = headers["strict-transport-security"] ?? "";
      expect(hsts).toContain("max-age=63072000");
      expect(hsts).toContain("includeSubDomains");
      expect(hsts).toContain("preload");

      const csp = headers["content-security-policy"] ?? "";
      expect(csp).toContain("default-src 'self'");
      expect(csp).toContain("object-src 'none'");
      expect(csp).toContain("base-uri 'self'");
      expect(csp).toContain("form-action 'none'");
      expect(csp).toContain("frame-ancestors 'none'");
      expect(csp).not.toContain("unsafe-eval");

      expect(headers["x-frame-options"]).toBe("DENY");
      expect(headers["x-content-type-options"]).toBe("nosniff");

      const pp = headers["permissions-policy"] ?? "";
      expect(pp).toContain("camera=()");
      expect(pp).toContain("microphone=()");
      expect(pp).toContain("geolocation=()");
      expect(pp).not.toContain("interest-cohort");

      expect(headers["cross-origin-opener-policy"]).toBe("same-origin");
      expect(headers["cross-origin-resource-policy"]).toBe("same-origin");
    }
  });

  test("Review Focus #4 (Mobile 375x812 + reducedMotion): LatticeFallbackSvg renders visibly on / and zero horizontal overflow on all 7 routes", async ({
    page,
  }, testInfo) => {
    test.skip(testInfo.project.name !== "mobile-chromium", "Mobile check runs in mobile-chromium");

    mkdirSync(VISUAL_DIR, { recursive: true });
    await page.emulateMedia({ reducedMotion: "reduce" });
    const monitors = attachMonitors(page);

    for (const route of PAGE_ROUTES) {
      const response = await page.goto(route, { waitUntil: "load" });
      expect(response?.status(), `Mobile status on ${route}`).toBe(200);
      await expect(page.locator("h1").first()).toBeVisible();

      if (route === "/") {
        const fallbackSvg = page.locator(
          'svg[aria-label*="Interactive 2D Verification Lattice"]',
        );
        await expect(fallbackSvg).toBeVisible();
        await page.screenshot({
          path: resolve(VISUAL_DIR, "mobile-home.png"),
          fullPage: true,
        });
      }

      const overflowCheck = await page.evaluate(() => ({
        scrollWidth: document.documentElement.scrollWidth,
        innerWidth: window.innerWidth,
      }));
      expect(
        overflowCheck.scrollWidth,
        `Horizontal overflow on mobile ${route}: scrollWidth=${overflowCheck.scrollWidth} > innerWidth=${overflowCheck.innerWidth}`,
      ).toBeLessThanOrEqual(overflowCheck.innerWidth);
    }

    expect(monitors.consoleErrors).toEqual([]);
    expect(monitors.pageErrors).toEqual([]);
    expect(monitors.cspViolations).toEqual([]);
    expect(monitors.consolePolicyWarnings).toEqual([]);
  });

  test("Review Focus #5 (Dual-Voice Parity): ?mode=arena vs ?mode=referee switches headings while KPIs, axioms, and honest-loss boundaries remain byte-identical", async ({
    page,
  }, testInfo) => {
    test.skip(testInfo.project.name !== "desktop-chromium", "Dual-voice check runs in desktop-chromium");

    const monitors = attachMonitors(page);

    // 1. Check / in Arena vs Referee mode
    await page.goto("/?mode=arena", { waitUntil: "load" });
    await expect(page.getByTestId("voice-page-heading")).toContainText("Single-Kernel Proof Mill");
    const homeArenaHeading = (await page.getByTestId("voice-page-heading").innerText()).trim();
    const homeArenaEyebrow = (await page.getByTestId("voice-page-eyebrow").innerText()).trim();
    const homeArenaHonest = (
      await page.locator('aside[aria-label*="Epistemic boundaries"]').innerText()
    ).trim();
    const homeArenaBody = await page.locator("main").innerText();
    for (const invariant of ["227,377", "40", "52", "0 / 2,000"]) {
      expect(homeArenaBody).toContain(invariant);
    }

    await page.goto("/?mode=referee", { waitUntil: "load" });
    await expect(page.getByTestId("voice-page-heading")).toContainText(
      "Comparative Formal Verification",
    );
    const homeRefHeading = (await page.getByTestId("voice-page-heading").innerText()).trim();
    const homeRefEyebrow = (await page.getByTestId("voice-page-eyebrow").innerText()).trim();
    const homeRefHonest = (
      await page.locator('aside[aria-label*="Epistemic boundaries"]').innerText()
    ).trim();
    const homeRefBody = await page.locator("main").innerText();

    expect(homeRefHeading).not.toBe(homeArenaHeading);
    expect(homeRefEyebrow).not.toBe(homeArenaEyebrow);
    expect(homeRefHonest).toBe(homeArenaHonest);
    for (const invariant of ["227,377", "40", "52", "0 / 2,000"]) {
      expect(homeRefBody).toContain(invariant);
    }

    // 2. Check /audit in Arena vs Referee mode (including live UI toggle)
    await page.goto("/audit?mode=arena", { waitUntil: "load" });
    await expect(page.getByTestId("voice-page-heading")).toContainText("52 Strictly Unique");
    const auditArenaHeading = (await page.getByTestId("voice-page-heading").innerText()).trim();
    const auditArenaHonest = (
      await page.locator('aside[aria-label*="Epistemic boundaries"]').innerText()
    ).trim();

    await page.getByRole("button", { name: "REFEREE", exact: true }).click();
    await expect(page.getByTestId("voice-page-heading")).not.toHaveText(auditArenaHeading);
    const auditRefHeading = (await page.getByTestId("voice-page-heading").innerText()).trim();
    const auditRefHonest = (
      await page.locator('aside[aria-label*="Epistemic boundaries"]').innerText()
    ).trim();
    const auditRefBody = await page.locator("main").innerText();

    expect(auditRefHeading).not.toBe(auditArenaHeading);
    expect(auditRefHonest).toBe(auditArenaHonest);
    for (const invariant of ["227,377", "40", "52", "0 / 2,000"]) {
      expect(auditRefBody).toContain(invariant);
    }

    // 3. Check /verify axioms remain byte-identical across Arena & Referee modes
    await page.goto("/verify?mode=arena", { waitUntil: "load" });
    await expect(page.getByTestId("voice-page-heading")).toContainText("Zero-Mathlib Lean 4.35.0");
    const verifyArenaHeading = (await page.getByTestId("voice-page-heading").innerText()).trim();
    const verifyArenaAxioms = (await page.locator("#axioms").innerText()).trim();

    await page.goto("/verify?mode=referee", { waitUntil: "load" });
    await expect(page.getByTestId("voice-page-heading")).toContainText("Machine-Checked Lean");
    const verifyRefHeading = (await page.getByTestId("voice-page-heading").innerText()).trim();
    const verifyRefAxioms = (await page.locator("#axioms").innerText()).trim();

    expect(verifyRefHeading).not.toBe(verifyArenaHeading);
    expect(verifyRefAxioms).toBe(verifyArenaAxioms);
    expect(verifyRefAxioms).toContain("0 Classical.choice · 0 sorry · 48 Theorems");

    expect(monitors.consoleErrors).toEqual([]);
    expect(monitors.pageErrors).toEqual([]);
    expect(monitors.cspViolations).toEqual([]);
  });

  test("Desktop: interactive ORMEC simulator crossover, passive forensics re-check, and visual screenshot capture", async ({
    page,
  }, testInfo) => {
    test.skip(testInfo.project.name !== "desktop-chromium", "Visual capture runs in desktop-chromium");

    mkdirSync(VISUAL_DIR, { recursive: true });
    const monitors = attachMonitors(page);

    // 1. Capture desktop /
    await page.goto("/?mode=arena", { waitUntil: "load" });
    await expect(page.getByTestId("voice-page-heading")).toBeVisible();
    await page.waitForTimeout(700);
    await page.screenshot({
      path: resolve(VISUAL_DIR, "desktop-home.png"),
      fullPage: true,
    });

    // 2. Test /scorecard ORMEC simulator crossover & capture screenshot
    await page.goto("/scorecard", { waitUntil: "load" });
    await expect(page.locator("#ormec")).toBeVisible();
    await page.waitForTimeout(700);
    await page.screenshot({
      path: resolve(VISUAL_DIR, "desktop-scorecard.png"),
      fullPage: true,
    });

    await page.getByRole("button", { name: /Pure Raw Speed 0\/0\/0\/100/i }).click();
    await expect(page.locator("#ormec")).toContainText("jleguina");
    await expect(page.locator("#ormec")).toContainText("HONEST SPEED-DOMINATED REGIME");

    await page.getByRole("button", { name: /Standard 30\/30\/25\/15/i }).click();
    await expect(page.locator("#ormec")).toContainText("KERNEL-PROVED 0THERNES DOMINANCE");

    // 3. Capture /audit
    await page.goto("/audit", { waitUntil: "load" });
    await expect(page.getByTestId("voice-page-heading")).toBeVisible();
    await page.waitForTimeout(400);
    await page.screenshot({
      path: resolve(VISUAL_DIR, "desktop-audit.png"),
      fullPage: true,
    });

    // 4. Test /forensics live passive re-check button & capture screenshot
    await page.goto("/forensics", { waitUntil: "load" });
    await expect(page.getByTestId("voice-page-heading")).toBeVisible();
    await page.getByRole("button", { name: /Re-Run Passive Check/i }).click();
    await page.waitForTimeout(400);
    await page.screenshot({
      path: resolve(VISUAL_DIR, "desktop-forensics.png"),
      fullPage: true,
    });

    // 5. Capture /explorer, /paper, /verify for thorough visual audit
    await page.goto("/explorer", { waitUntil: "load" });
    await expect(page.getByTestId("voice-page-heading")).toBeVisible();
    await page.screenshot({
      path: resolve(VISUAL_DIR, "desktop-explorer.png"),
      fullPage: false,
    });

    await page.goto("/paper", { waitUntil: "load" });
    await expect(page.getByTestId("pdf-compiling-badge")).toBeVisible();
    await page.screenshot({
      path: resolve(VISUAL_DIR, "desktop-paper.png"),
      fullPage: false,
    });

    await page.goto("/verify", { waitUntil: "load" });
    await expect(page.locator("#axioms")).toBeVisible();
    await page.screenshot({
      path: resolve(VISUAL_DIR, "desktop-verify.png"),
      fullPage: false,
    });

    expect(monitors.consoleErrors).toEqual([]);
    expect(monitors.pageErrors).toEqual([]);
    expect(monitors.cspViolations).toEqual([]);
    expect(monitors.consolePolicyWarnings).toEqual([]);
  });
});
