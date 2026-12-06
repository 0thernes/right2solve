// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import type { NextRequest } from "next/server";
import { getAuditData } from "@/lib/data-loader";
import {
  AuditQuerySchema,
  R7_CLASSES,
  pickSearchParams,
} from "@/lib/schemas";
import { badQueryResponse, jsonResponse } from "@/lib/security-headers";

export const runtime = "nodejs";

export async function GET(request: NextRequest) {
  const rawParams = pickSearchParams(request.nextUrl.searchParams, [
    "domain",
    "class",
    "r7_class",
    "severity",
    "q",
  ]);
  const parsed = AuditQuerySchema.safeParse(rawParams);
  if (!parsed.success) {
    return badQueryResponse(
      parsed.error.issues.map((issue) => String(issue.path[0] ?? "query")),
    );
  }

  const { domain, severity, q } = parsed.data;
  const effectiveClass = parsed.data.r7_class ?? parsed.data.class ?? "all";
  const qLower = q.trim().toLowerCase();

  const dataset = getAuditData();
  const findings = dataset.findings.filter((item) => {
    if (domain !== "all" && item.domain !== domain) return false;
    if (effectiveClass !== "all" && item.r7_class !== effectiveClass) return false;
    if (severity !== "all" && item.severity !== severity) return false;
    if (qLower) {
      const haystack = [
        item.id,
        item.title,
        item.evidence_summary,
        item.r2s_defense,
        item.source_anchor,
        item.r7_class,
        item.domain,
      ]
        .join(" ")
        .toLowerCase();
      return haystack.includes(qLower);
    }
    return true;
  });

  const countsByClass: Record<string, number> = {};
  for (const cls of R7_CLASSES) {
    countsByClass[cls] = 0;
  }
  const countsByDomain: Record<string, number> = {
    math_formal: 0,
    cyber_web: 0,
  };
  for (const item of findings) {
    countsByClass[item.r7_class] = (countsByClass[item.r7_class] ?? 0) + 1;
    countsByDomain[item.domain] = (countsByDomain[item.domain] ?? 0) + 1;
  }

  return jsonResponse(
    {
      total: findings.length,
      counts_by_class: countsByClass,
      counts_by_domain: countsByDomain,
      findings,
    },
    { cacheControl: "public, s-maxage=3600, stale-while-revalidate=86400" },
  );
}
