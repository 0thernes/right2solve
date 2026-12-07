// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import type { NextRequest } from "next/server";
import { getLtsErrataData } from "@/lib/data-loader";
import {
  ERRATA_CATEGORIES,
  LtsErrataQuerySchema,
  pickSearchParams,
} from "@/lib/schemas";
import { badQueryResponse, jsonResponse } from "@/lib/security-headers";

export const runtime = "nodejs";

export async function GET(request: NextRequest) {
  const rawParams = pickSearchParams(request.nextUrl.searchParams, [
    "category",
    "kind",
    "q",
  ]);
  const parsed = LtsErrataQuerySchema.safeParse(rawParams);
  if (!parsed.success) {
    return badQueryResponse(
      parsed.error.issues.map((issue) => String(issue.path[0] ?? "query")),
    );
  }

  const { category, kind, q } = parsed.data;
  const qLower = q.trim().toLowerCase();
  const dataset = getLtsErrataData();

  const issues = dataset.issues.filter((item) => {
    if (category !== "all" && item.category !== category) return false;
    if (kind !== "all" && item.issue_kind !== kind) return false;
    if (qLower) {
      const haystack = [
        `#${item.number}`,
        item.target_id,
        item.category,
        item.issue_kind,
        item.title,
      ]
        .join(" ")
        .toLowerCase();
      return haystack.includes(qLower);
    }
    return true;
  });

  const countsByCategory: Record<string, number> = {};
  for (const cat of ERRATA_CATEGORIES) {
    countsByCategory[cat] = 0;
  }
  let reviewReports = 0;
  let infraReports = 0;
  for (const item of issues) {
    countsByCategory[item.category] = (countsByCategory[item.category] ?? 0) + 1;
    if (item.issue_kind === "review_report") {
      reviewReports += 1;
    } else {
      infraReports += 1;
    }
  }

  return jsonResponse(
    {
      ...dataset,
      summary: {
        ...dataset.summary,
        total_issues: issues.length,
        review_reports: reviewReports,
        infra_reports: infraReports,
        counts_by_category: countsByCategory,
      },
      issues,
    },
    { cacheControl: "public, s-maxage=3600, stale-while-revalidate=86400" },
  );
}
