// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import { defineConfig, devices } from "@playwright/test";

const baseURL = process.env.PLAYWRIGHT_BASE_URL ?? "http://127.0.0.1:3100";

// Ensure loopback webServer health checks bypass any ambient HTTP(S) proxy
const existingNoProxy = process.env.NO_PROXY ?? process.env.no_proxy ?? "";
const loopbackHosts = ["127.0.0.1", "localhost"];
const mergedNoProxy = Array.from(
  new Set([
    ...existingNoProxy
      .split(",")
      .map((s) => s.trim())
      .filter(Boolean),
    ...loopbackHosts,
  ]),
).join(",");
process.env.NO_PROXY = mergedNoProxy;
process.env.no_proxy = mergedNoProxy;

export default defineConfig({
  testDir: "./tests",
  testMatch: "**/*.spec.ts",
  fullyParallel: true,
  forbidOnly: Boolean(process.env.CI),
  retries: process.env.CI ? 1 : 0,
  reporter: [["list"], ["html", { open: "never" }]],
  use: {
    baseURL,
    trace: "retain-on-failure",
  },
  projects: [
    {
      name: "desktop-chromium",
      use: { ...devices["Desktop Chrome"], viewport: { width: 1440, height: 900 } },
    },
    {
      name: "mobile-chromium",
      use: { ...devices["Pixel 7"], viewport: { width: 375, height: 812 } },
    },
  ],
  ...(process.env.PLAYWRIGHT_BASE_URL
    ? {}
    : {
        webServer: {
          command: "npm run start -- -p 3100 -H 127.0.0.1",
          url: "http://127.0.0.1:3100/api/health",
          env: {
            LTS_PROBE_DISABLED: "1",
          },
          reuseExistingServer: !process.env.CI,
          timeout: 60_000,
        },
      }),
});
