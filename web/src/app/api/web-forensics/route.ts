// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import { pollWebForensics } from "@/lib/live-poller";
import { jsonResponse } from "@/lib/security-headers";

export const runtime = "nodejs";
export const revalidate = 600;

export async function GET() {
  const payload = await pollWebForensics();
  return jsonResponse(payload, {
    cacheControl: "public, s-maxage=600, stale-while-revalidate=3600",
  });
}
