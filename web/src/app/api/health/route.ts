// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import {
  APP_VERSION,
  getUptimeSeconds,
  verifyDatasetsSha256,
} from "@/lib/data-loader";
import { jsonResponse } from "@/lib/security-headers";

export const runtime = "nodejs";
export const dynamic = "force-dynamic";

export async function GET() {
  const datasetSha256Ok = verifyDatasetsSha256();
  return jsonResponse(
    {
      status: datasetSha256Ok ? "ok" : "degraded",
      version: APP_VERSION,
      dataset_sha256_ok: datasetSha256Ok,
      uptime_s: getUptimeSeconds(),
      checked_utc: new Date().toISOString(),
    },
    { cacheControl: "no-store" },
  );
}
