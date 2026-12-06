// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import type { NextRequest } from "next/server";
import { getSolversData } from "@/lib/data-loader";
import {
  SolversQuerySchema,
  pickSearchParams,
  type SolverRecord,
} from "@/lib/schemas";
import { badQueryResponse, jsonResponse } from "@/lib/security-headers";

export const runtime = "nodejs";

function compareSolvers(
  a: SolverRecord,
  b: SolverRecord,
  sort: "rank" | "official_points" | "confirmed_research" | "flagged_rate_bps" | "total_prs",
  dir: "asc" | "desc",
): number {
  const diff = a[sort] - b[sort];
  if (diff !== 0) {
    return dir === "asc" ? diff : -diff;
  }
  return a.rank - b.rank;
}

export async function GET(request: NextRequest) {
  const rawParams = pickSearchParams(request.nextUrl.searchParams, [
    "view",
    "page",
    "limit",
    "sort",
    "order",
    "dir",
    "q",
  ]);
  const parsed = SolversQuerySchema.safeParse(rawParams);
  if (!parsed.success) {
    return badQueryResponse(
      parsed.error.issues.map((issue) => String(issue.path[0] ?? "query")),
    );
  }

  const { view, page, limit, sort, order, dir, q } = parsed.data;
  if (order && dir && order !== dir) {
    return badQueryResponse(["order", "dir"]);
  }
  const effectiveDir = order ?? dir ?? "asc";

  const dataset = getSolversData();
  const qLower = q.trim().toLowerCase();
  const filtered = qLower
    ? dataset.rows.filter((row) => row.handle.toLowerCase().includes(qLower))
    : [...dataset.rows];

  filtered.sort((a, b) => compareSolvers(a, b, sort, effectiveDir));

  if (view === "scatter") {
    return jsonResponse(
      {
        view: "scatter",
        total: filtered.length,
        page: 1,
        limit: Math.max(1, filtered.length),
        rows: filtered,
      },
      { cacheControl: "public, s-maxage=3600, stale-while-revalidate=86400" },
    );
  }

  const start = (page - 1) * limit;
  const rows = filtered.slice(start, start + limit);

  return jsonResponse(
    {
      view: "table",
      total: filtered.length,
      page,
      limit,
      rows,
    },
    { cacheControl: "public, s-maxage=3600, stale-while-revalidate=86400" },
  );
}
