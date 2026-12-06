// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import type { NextRequest } from "next/server";
import { getExplorerData } from "@/lib/data-loader";
import { ExplorerQuerySchema, pickSearchParams } from "@/lib/schemas";
import { badQueryResponse, jsonResponse } from "@/lib/security-headers";

export const runtime = "nodejs";

export async function GET(request: NextRequest) {
  const rawParams = pickSearchParams(request.nextUrl.searchParams, ["tier", "q"]);
  const parsed = ExplorerQuerySchema.safeParse(rawParams);
  if (!parsed.success) {
    return badQueryResponse(
      parsed.error.issues.map((issue) => String(issue.path[0] ?? "query")),
    );
  }

  const { tier, q } = parsed.data;
  const qLower = q.trim().toLowerCase();
  const dataset = getExplorerData();

  const papers =
    tier === "bridges"
      ? []
      : dataset.papers.filter((paper) => {
          if (tier === "tier1" && paper.tier !== "tier1") return false;
          if (tier === "tier2" && paper.tier !== "tier2") return false;
          if (qLower) {
            const haystack = [
              paper.id,
              paper.slug,
              paper.title,
              paper.domain ?? "",
              paper.zenodo_doi ?? "",
              paper.palomar_id ?? "",
            ]
              .join(" ")
              .toLowerCase();
            return haystack.includes(qLower);
          }
          return true;
        });

  const bridges = dataset.bridges.filter((bridge) => {
    if (!qLower) return true;
    const haystack = [
      bridge.id,
      bridge.archive_id,
      bridge.repo,
      bridge.lts_target,
      bridge.summary,
    ]
      .join(" ")
      .toLowerCase();
    return haystack.includes(qLower);
  });

  return jsonResponse(
    {
      summary: dataset.summary,
      papers,
      bridges,
    },
    { cacheControl: "public, s-maxage=3600, stale-while-revalidate=86400" },
  );
}
