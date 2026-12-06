// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";
import rawAudit from "@/data/audit.json";
import rawExplorer from "@/data/explorer.json";
import rawScorecard from "@/data/scorecard.json";
import rawSolvers from "@/data/solvers.json";
import rawWebForensics from "@/data/web_forensics_baseline.json";
import {
  AuditDatasetSchema,
  ExplorerDatasetSchema,
  ScorecardDatasetSchema,
  SolversDatasetSchema,
  WebForensicsBaselineSchema,
  type AuditDataset,
  type ExplorerDataset,
  type ScorecardDataset,
  type SolversDataset,
  type WebForensicsBaseline,
} from "@/lib/schemas";

export const APP_VERSION = "1.0.0";
export const PROCESS_STARTED_AT_MS = Date.now();

/**
 * Canonical SHA-256 digests matching `data/MANIFEST.sha256` verbatim.
 * Verified on disk by `/api/health` and cross-checked in `web/tests/api.test.ts`.
 */
export const EXPECTED_DATASET_SHA256: Readonly<Record<string, string>> = Object.freeze({
  "audit.json": "b06a649d188cee93f7d0d0a887c8e2a1309fadc7d4a8d03aab649a6ca66e0916",
  "explorer.json": "e9864a526fbeff52e76980d23fed7056ed7eef14e5768501dcfca8b5d660969b",
  "scorecard.json": "e76c1515eecca5beea85b9fae4f098f8e8a03b4416d9cf33773db51e9a7a300d",
  "solvers.json": "d1fa6fd2d3f73ba515cae0f333058605b85d91eba6501a33bf9645fb686896a5",
  "web_forensics_baseline.json":
    "f572cf3dfafe5d82026196562015238aae3b9c556f1718283281c102d611438c",
});

let cachedScorecard: ScorecardDataset | null = null;
let cachedSolvers: SolversDataset | null = null;
let cachedAudit: AuditDataset | null = null;
let cachedExplorer: ExplorerDataset | null = null;
let cachedWebForensics: WebForensicsBaseline | null = null;

export function getScorecardData(): ScorecardDataset {
  if (!cachedScorecard) {
    cachedScorecard = ScorecardDatasetSchema.parse(rawScorecard);
  }
  return cachedScorecard;
}

export function getSolversData(): SolversDataset {
  if (!cachedSolvers) {
    cachedSolvers = SolversDatasetSchema.parse(rawSolvers);
  }
  return cachedSolvers;
}

export function getAuditData(): AuditDataset {
  if (!cachedAudit) {
    cachedAudit = AuditDatasetSchema.parse(rawAudit);
  }
  return cachedAudit;
}

export function getExplorerData(): ExplorerDataset {
  if (!cachedExplorer) {
    cachedExplorer = ExplorerDatasetSchema.parse(rawExplorer);
  }
  return cachedExplorer;
}

export function getWebForensicsBaseline(): WebForensicsBaseline {
  if (!cachedWebForensics) {
    cachedWebForensics = WebForensicsBaselineSchema.parse(rawWebForensics);
  }
  return cachedWebForensics;
}

function resolveDatasetPath(filename: string): string | null {
  const candidates = [
    join(process.cwd(), "src", "data", filename),
    join(process.cwd(), "web", "src", "data", filename),
    join(process.cwd(), "data", filename),
  ];
  for (const candidate of candidates) {
    if (existsSync(/*turbopackIgnore: true*/ candidate)) {
      return candidate;
    }
  }
  return null;
}

/**
 * Cryptographically verifies all 5 dataset files against EXPECTED_DATASET_SHA256.
 * `next.config.ts` explicitly traces `./src/data/*.json` via `outputFileTracingIncludes`.
 */
export function verifyDatasetsSha256(): boolean {
  for (const [filename, expectedDigest] of Object.entries(EXPECTED_DATASET_SHA256)) {
    const filePath = resolveDatasetPath(filename);
    if (!filePath) {
      return false;
    }
    const actualDigest = createHash("sha256")
      .update(readFileSync(/*turbopackIgnore: true*/ filePath))
      .digest("hex");
    if (actualDigest !== expectedDigest) {
      return false;
    }
  }
  return true;
}

export function getUptimeSeconds(): number {
  return Math.max(0, Math.round((Date.now() - PROCESS_STARTED_AT_MS) / 100) / 10);
}

/**
 * Reads the verbatim 48-line Lean 4.35.0 `#print axioms` output from
 * `web/src/data/axioms-verbatim.txt` (byte-identical mirror of `lean/AXIOMS_VERBATIM.txt`
 * so Vercel deploys with `Root Directory = web` never read outside `web/`).
 */
export function getVerbatimAxiomsText(): string {
  const candidates = [
    join(process.cwd(), "src", "data", "axioms-verbatim.txt"),
    join(process.cwd(), "web", "src", "data", "axioms-verbatim.txt"),
    join(process.cwd(), "lean", "AXIOMS_VERBATIM.txt"),
  ];
  for (const candidate of candidates) {
    if (existsSync(/*turbopackIgnore: true*/ candidate)) {
      return readFileSync(/*turbopackIgnore: true*/ candidate, "utf8").trimEnd();
    }
  }
  throw new Error("axioms-verbatim.txt missing from web/src/data/");
}

export const WHITE_PAPER_PDF_PUBLIC_PATH = "/paper/Donahue_2026_right2solve_forensic_audit.pdf";

/**
 * Server-side existence check for the frozen AMS-LaTeX PDF (Pre-Flight Ruling).
 * Returns false pre-Task 7 (so `/paper` renders a clean compiling badge with zero 404 links)
 * and automatically flips to true once Task 7 writes `web/public/paper/Donahue_2026_right2solve_forensic_audit.pdf`.
 */
export function checkWhitePaperPdfExists(): boolean {
  const candidates = [
    join(process.cwd(), "public", "paper", "Donahue_2026_right2solve_forensic_audit.pdf"),
    join(process.cwd(), "web", "public", "paper", "Donahue_2026_right2solve_forensic_audit.pdf"),
  ];
  return candidates.some((candidate) => existsSync(/*turbopackIgnore: true*/ candidate));
}
