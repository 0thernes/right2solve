// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import { NextResponse } from "next/server";

/**
 * Grade A+ Content-Security-Policy for right2solve.com.
 *
 * Strategy Note (Tasks 4–6):
 * - Zero `'unsafe-eval'` unconditionally (production and dev).
 * - Uses static `next.config.ts` headers rather than dynamic per-request nonce `proxy.ts`
 *   so all 7 App Router pages retain static prerendering / CDN edge caching and KaTeX
 *   math positioning + ECharts tooltip inline styles render with zero CSP violations.
 * - `script-src 'self' 'unsafe-inline'` permits Next.js 16 App Router static hydration
 *   chunks and static Schema.org JSON-LD blocks without eval; all user input is zero-DB
 *   read-only and Zod-validated with zero HTML reflection.
 * - `worker-src 'self' blob:` and `img-src 'self' data: blob:` support WebGL/Three.js
 *   and ECharts canvas exports cleanly.
 */
export const CONTENT_SECURITY_POLICY = [
  "default-src 'self'",
  "script-src 'self' 'unsafe-inline'",
  "style-src 'self' 'unsafe-inline'",
  "img-src 'self' data: blob:",
  "font-src 'self'",
  "connect-src 'self'",
  "worker-src 'self' blob:",
  "object-src 'none'",
  "base-uri 'self'",
  "form-action 'none'",
  "frame-ancestors 'none'",
  "upgrade-insecure-requests",
].join("; ");

export const PERMISSIONS_POLICY = [
  "accelerometer=()",
  "autoplay=()",
  "camera=()",
  "display-capture=()",
  "geolocation=()",
  "gyroscope=()",
  "magnetometer=()",
  "microphone=()",
  "payment=()",
  "usb=()",
  "interest-cohort=()",
].join(", ");

export interface SecurityHeaderEntry {
  readonly key: string;
  readonly value: string;
}

export const SECURITY_HEADERS: readonly SecurityHeaderEntry[] = [
  {
    key: "Strict-Transport-Security",
    value: "max-age=63072000; includeSubDomains; preload",
  },
  {
    key: "Content-Security-Policy",
    value: CONTENT_SECURITY_POLICY,
  },
  {
    key: "X-Frame-Options",
    value: "DENY",
  },
  {
    key: "X-Content-Type-Options",
    value: "nosniff",
  },
  {
    key: "Referrer-Policy",
    value: "strict-origin-when-cross-origin",
  },
  {
    key: "Permissions-Policy",
    value: PERMISSIONS_POLICY,
  },
  {
    key: "Cross-Origin-Opener-Policy",
    value: "same-origin",
  },
  {
    key: "Cross-Origin-Resource-Policy",
    value: "same-origin",
  },
  {
    key: "X-DNS-Prefetch-Control",
    value: "off",
  },
] as const;

export const RIGHT2SOLVE_REFERENCE_HEADERS: Record<string, string | null> = {
  "content-security-policy": CONTENT_SECURITY_POLICY,
  "strict-transport-security": "max-age=63072000; includeSubDomains; preload",
  "x-frame-options": "DENY",
  "x-content-type-options": "nosniff",
  "referrer-policy": "strict-origin-when-cross-origin",
  "permissions-policy": PERMISSIONS_POLICY,
  "cross-origin-opener-policy": "same-origin",
  "cross-origin-resource-policy": "same-origin",
  "cache-control": "public, s-maxage=600, stale-while-revalidate=3600",
};

export function jsonResponse(
  body: unknown,
  options: { status?: number; cacheControl: string },
): NextResponse {
  const headers = new Headers();
  headers.set("Content-Type", "application/json; charset=utf-8");
  headers.set("Cache-Control", options.cacheControl);
  for (const h of SECURITY_HEADERS) {
    headers.set(h.key, h.value);
  }
  return new NextResponse(JSON.stringify(body), {
    status: options.status ?? 200,
    headers,
  });
}

/**
 * Returns HTTP 400 ErrorResponse with zero raw user-input reflection.
 */
export function badQueryResponse(fieldNames: readonly string[]): NextResponse {
  const uniqueFields = Array.from(
    new Set(
      fieldNames.map((f) =>
        /^[A-Za-z0-9_]+$/.test(f) ? f : "query",
      ),
    ),
  );
  const issues =
    uniqueFields.length > 0
      ? uniqueFields.map((f) => `Invalid parameter: ${f}`)
      : ["Invalid query parameters"];

  return jsonResponse(
    {
      error: "Invalid query parameters",
      code: "BAD_QUERY_PARAM",
      issues,
    },
    { status: 400, cacheControl: "no-store" },
  );
}
