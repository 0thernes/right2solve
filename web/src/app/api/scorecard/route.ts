// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import type { NextRequest } from "next/server";
import { getScorecardData } from "@/lib/data-loader";
import { ScorecardQuerySchema, pickSearchParams } from "@/lib/schemas";
import {
  STANDARD_WEIGHTS,
  normalizeWeights,
  rankEntities,
} from "@/lib/scoring";
import { badQueryResponse, jsonResponse } from "@/lib/security-headers";

export const runtime = "nodejs";

export async function GET(request: NextRequest) {
  const rawParams = pickSearchParams(request.nextUrl.searchParams, [
    "wA",
    "wF",
    "wR",
    "wC",
  ]);
  const parsed = ScorecardQuerySchema.safeParse(rawParams);
  if (!parsed.success) {
    return badQueryResponse(
      parsed.error.issues.map((issue) => String(issue.path[0] ?? "query")),
    );
  }

  const scorecard = getScorecardData();
  const hasCustomWeights =
    parsed.data.wA !== undefined ||
    parsed.data.wF !== undefined ||
    parsed.data.wR !== undefined ||
    parsed.data.wC !== undefined;

  if (!hasCustomWeights) {
    return jsonResponse(scorecard, {
      cacheControl: "public, s-maxage=3600, stale-while-revalidate=86400",
    });
  }

  const normalized = normalizeWeights({
    wA: parsed.data.wA ?? STANDARD_WEIGHTS.wA,
    wF: parsed.data.wF ?? STANDARD_WEIGHTS.wF,
    wR: parsed.data.wR ?? STANDARD_WEIGHTS.wR,
    wC: parsed.data.wC ?? STANDARD_WEIGHTS.wC,
  });

  const ranked = rankEntities(scorecard.entities, normalized).map((r) => ({
    entity_id: r.entity_id,
    asoi: r.asoi,
    fvtai: r.fvtai,
    rsei: r.rsei,
    rcti: r.rcti,
    ormec1000: r.ormec1000,
  }));

  return jsonResponse(
    {
      ...scorecard,
      weights: normalized,
      scores: ranked,
    },
    { cacheControl: "public, s-maxage=3600, stale-while-revalidate=86400" },
  );
}
