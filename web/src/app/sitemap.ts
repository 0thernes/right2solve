// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import type { MetadataRoute } from "next";

const SITE_URL = (process.env.SITE_URL ?? "https://right2solve.com").replace(/\/+$/, "");
const BASELINE_LAST_MODIFIED = new Date("2026-12-07T13:08:47Z");

const ROUTES: ReadonlyArray<{ path: string; priority: number }> = [
  { path: "/", priority: 1.0 },
  { path: "/scorecard", priority: 0.9 },
  { path: "/audit", priority: 0.9 },
  { path: "/errata", priority: 0.9 },
  { path: "/explorer", priority: 0.85 },
  { path: "/forensics", priority: 0.85 },
  { path: "/paper", priority: 0.9 },
  { path: "/verify", priority: 0.9 },
];

export default function sitemap(): MetadataRoute.Sitemap {
  return ROUTES.map((route) => ({
    url: `${SITE_URL}${route.path === "/" ? "" : route.path}`,
    lastModified: BASELINE_LAST_MODIFIED,
    changeFrequency: "weekly",
    priority: route.priority,
  }));
}
