// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import { z } from "zod";

export const R7_CLASSES = [
  "bug",
  "error",
  "issue",
  "problem",
  "concern",
  "dilemma",
  "conflict",
  "gap",
  "hole",
  "blindspot",
] as const;

export type R7Class = (typeof R7_CLASSES)[number];

export const R7ClassSchema = z.enum(R7_CLASSES);
export const AuditDomainSchema = z.enum(["math_formal", "cyber_web"]);
export const AuditSeveritySchema = z.enum(["critical", "high", "medium"]);

export const ERRATA_CATEGORIES = [
  "loophole",
  "settled",
  "overwrite",
  "wiki_ledger",
  "infra_checker",
] as const;

export type ErrataCategory = (typeof ERRATA_CATEGORIES)[number];
export const ErrataCategorySchema = z.enum(ERRATA_CATEGORIES);
export const ErrataIssueKindSchema = z.enum(["review_report", "infra_bug"]);

/**
 * Safe search query string: allows alphanumeric, spaces, and benign identifier punctuation
 * (`_`, `#`, `.`, `:`, `-`), while strictly rejecting `..`, `/`, `\`, `<`, `>`, `;`, quotes, etc.
 */
export const SafeSearchQuerySchema = z
  .string()
  .max(64)
  .regex(/^[A-Za-z0-9_#.: -]*$/)
  .refine((val) => !val.includes(".."), { message: "Disallowed sequence" });

function strictQueryInt(min: number, max: number) {
  return z
    .string()
    .regex(/^\d+$/)
    .transform((s) => Number.parseInt(s, 10))
    .pipe(z.number().int().min(min).max(max));
}

// ---------------------------------------------------------------------------
// Core Entity & Dataset Schemas
// ---------------------------------------------------------------------------

export const ErrorResponseSchema = z.strictObject({
  error: z.string(),
  code: z.literal("BAD_QUERY_PARAM"),
  issues: z.array(z.string()).optional(),
});
export type ErrorResponse = z.infer<typeof ErrorResponseSchema>;

export const HealthResponseSchema = z.strictObject({
  status: z.enum(["ok", "degraded"]),
  version: z.string(),
  dataset_sha256_ok: z.boolean(),
  uptime_s: z.number().min(0),
  checked_utc: z.string().datetime(),
});
export type HealthResponse = z.infer<typeof HealthResponseSchema>;

export const EntityMetricsSchema = z
  .strictObject({
    id: z.string(),
    name: z.string(),
    role: z.string(),
    frozen_pdfs: z.number().int().min(0),
    dois: z.number().int().min(0),
    swhids: z.number().int().min(0),
    has_orcid: z.boolean(),
    confirmed_research: z.number().int().min(0),
    reviewed_total: z.number().int().min(0),
    flagged_bogus: z.number().int().min(0),
    independent_kernels: z.number().int().min(0),
    zero_mathlib_pct: z.number().int().min(0).max(100),
    choice_free_pct: z.number().int().min(0).max(100),
    proved_theorems: z.number().int().min(0),
    has_palomar_tamper: z.boolean(),
    has_nonvacuity_adversarial: z.boolean(),
    zero_native_custom_ax: z.boolean(),
    auto_implicit_false: z.boolean(),
    oracle_languages: z.number().int().min(0),
    has_slsa: z.boolean(),
    has_rfc3161: z.boolean(),
    has_ots: z.boolean(),
    fair4rs_passed: z.number().int().min(0).max(16),
    has_claims_ledger: z.boolean(),
    has_prereg_limits: z.boolean(),
    raw_catalog_proofs: z.number().int().min(0),
    confirmed_oeis_forum: z.number().int().min(0),
    nine_day_prs: z.number().int().min(0),
  })
  .refine((m) => m.flagged_bogus <= m.reviewed_total, {
    message: "flagged_bogus cannot exceed reviewed_total",
  });

export const ScoreBreakdownSchema = z.strictObject({
  entity_id: z.string(),
  asoi: z.number().int().min(0).max(1000),
  fvtai: z.number().int().min(0).max(1000),
  rsei: z.number().int().min(0).max(1000),
  rcti: z.number().int().min(0).max(1000),
  ormec1000: z.number().int().min(0).max(100_000),
});

export const WeightVectorSchema = z.strictObject({
  wA: z.number().int().min(0).max(100),
  wF: z.number().int().min(0).max(100),
  wR: z.number().int().min(0).max(100),
  wC: z.number().int().min(0).max(100),
});

export const BenchmarkRowSchema = z.strictObject({
  id: z.number().int().min(1),
  domain: z.string(),
  metric: z.string(),
  othernes_public: z.string(),
  othernes: z.string(),
  lts_best: z.string(),
  lts_second: z.string(),
  rank: z.string(),
  percentile: z.string(),
  outcome: z.enum(["win", "parity", "honest_loss"]),
});

export const Top25XrayRowSchema = z.strictObject({
  rank: z.number().int().min(1),
  handle: z.string(),
  official_points: z.number().int().min(0),
  total_prs: z.number().int().min(0),
  steps: z.number().int().min(0),
  pending: z.number().int().min(0),
  confirmed_oeis: z.number().int().min(0),
  confirmed_non_oeis: z.number().int().min(0),
  confirmed_research: z.number().int().min(0),
  flagged_bogus: z.number().int().min(0),
  reviewed_total: z.number().int().min(0),
  flagged_rate_bps: z.number().int().min(0).max(10_000),
  wiki_lemmas: z.number().int().min(0),
  primary_model: z.string(),
});

export const ScorecardDatasetSchema = z.object({
  snapshot_utc: z.string(),
  meta: z.object({
    baseline_utc: z.string(),
    archive_commit: z.string(),
    epistemic_notice: z.string(),
    grand_problems_retired: z.string(),
    author: z.string(),
    orcid: z.string(),
  }),
  weights: WeightVectorSchema,
  othernes_summary: z.record(z.string(), z.union([z.number(), z.string()])),
  lts_ledger: z.record(z.string(), z.unknown()),
  entities: z.array(EntityMetricsSchema),
  scores: z.array(ScoreBreakdownSchema),
  benchmarks: z.array(BenchmarkRowSchema),
  top25_official_xray: z.array(Top25XrayRowSchema),
  historical_dec4_note: z.record(z.string(), z.unknown()),
});
export type ScorecardDataset = z.infer<typeof ScorecardDatasetSchema>;

export const ScorecardResponseSchema = ScorecardDatasetSchema;
export type ScorecardResponse = z.infer<typeof ScorecardResponseSchema>;

export const SolverRecordSchema = z.strictObject({
  rank: z.number().int().min(1),
  handle: z.string(),
  is_named: z.boolean(),
  official_points: z.number().int().min(0),
  total_prs: z.number().int().min(0),
  confirmed_open: z.number().int().min(0),
  confirmed_research: z.number().int().min(0),
  flagged_bogus: z.number().int().min(0),
  flagged_rate_bps: z.number().int().min(0).max(10_000),
  pending_prs: z.number().int().min(0),
});
export type SolverRecord = z.infer<typeof SolverRecordSchema>;

export const SolversDatasetSchema = z.strictObject({
  snapshot_utc: z.string(),
  total: z.number().int().min(0),
  named_count: z.number().int().min(0),
  named_policy: z.string(),
  rows: z.array(SolverRecordSchema),
});
export type SolversDataset = z.infer<typeof SolversDatasetSchema>;

export const SolversResponseSchema = z.strictObject({
  view: z.enum(["table", "scatter"]),
  total: z.number().int().min(0),
  page: z.number().int().min(1),
  limit: z.number().int().min(1),
  rows: z.array(SolverRecordSchema),
});
export type SolversResponse = z.infer<typeof SolversResponseSchema>;

export const AuditFindingSchema = z.strictObject({
  id: z.string(),
  domain: AuditDomainSchema,
  r7_class: R7ClassSchema,
  severity: AuditSeveritySchema,
  title: z.string(),
  evidence_summary: z.string(),
  source_anchor: z.string(),
  r2s_defense: z.string(),
});
export type AuditFinding = z.infer<typeof AuditFindingSchema>;

export const AuditDatasetSchema = z.strictObject({
  total: z.number().int().min(0),
  counts_by_class: z.record(z.string(), z.number().int().min(0)),
  counts_by_domain: z.record(z.string(), z.number().int().min(0)),
  findings: z.array(AuditFindingSchema),
});
export type AuditDataset = z.infer<typeof AuditDatasetSchema>;

export const AuditResponseSchema = AuditDatasetSchema;
export type AuditResponse = z.infer<typeof AuditResponseSchema>;

export const LtsErrataIssueSchema = z.strictObject({
  number: z.number().int().min(1),
  target_id: z.string(),
  category: ErrataCategorySchema,
  issue_kind: ErrataIssueKindSchema,
  state: z.enum(["open", "closed"]),
  labeled_review_report: z.boolean(),
  created_utc: z.string(),
  title: z.string(),
  url: z.string().url(),
});
export type LtsErrataIssue = z.infer<typeof LtsErrataIssueSchema>;

export const FrozenMonographSchema = z.strictObject({
  filename: z.string(),
  title: z.string(),
  scope: z.string(),
  source_path: z.string(),
  bytes: z.number().int().min(1),
  sha256: z.string().regex(/^[0-9a-f]{64}$/),
  github_url: z.string().url(),
});
export type FrozenMonograph = z.infer<typeof FrozenMonographSchema>;

export const LtsErrataDatasetSchema = z.strictObject({
  snapshot_utc: z.string(),
  handle: z.string(),
  author: z.string(),
  orcid: z.string(),
  target_repo: z.string(),
  auditor_profile_url: z.string().url(),
  github_issues_url: z.string().url(),
  policy: z.string(),
  epistemic_notice: z.string(),
  summary: z.strictObject({
    total_issues: z.number().int().min(0),
    review_reports: z.number().int().min(0),
    infra_reports: z.number().int().min(0),
    pull_requests_submitted: z.number().int().min(0),
    frozen_monographs: z.number().int().min(0),
    counts_by_category: z.record(z.string(), z.number().int().min(0)),
  }),
  issues: z.array(LtsErrataIssueSchema),
  monographs: z.array(FrozenMonographSchema),
});
export type LtsErrataDataset = z.infer<typeof LtsErrataDatasetSchema>;
export const LtsErrataResponseSchema = LtsErrataDatasetSchema;
export type LtsErrataResponse = z.infer<typeof LtsErrataResponseSchema>;

export const PaperRecordSchema = z.object({
  id: z.string(),
  slug: z.string(),
  title: z.string(),
  version: z.string(),
  commit_sha: z.string(),
  lean_theorems: z.number().int().min(0),
  zero_mathlib: z.boolean(),
  kernels: z.number().int().min(0),
  zenodo_doi: z.string().nullable(),
  swhid: z.string().nullable(),
  tier: z.enum(["tier1", "tier2"]),
  domain: z.string().optional(),
  date: z.string().optional(),
  repo_url: z.string().optional(),
  palomar_id: z.string().nullable().optional(),
});
export type PaperRecord = z.infer<typeof PaperRecordSchema>;

export const BridgeRecordSchema = z.strictObject({
  id: z.string(),
  ledger_ref: z.string(),
  archive_id: z.string(),
  repo: z.string(),
  commit_sha: z.string(),
  file: z.string(),
  lts_target: z.string(),
  axioms: z.string(),
  summary: z.string(),
  honesty_boundary: z.string(),
});
export type BridgeRecord = z.infer<typeof BridgeRecordSchema>;

export const ExplorerDatasetSchema = z.object({
  summary: z.record(z.string(), z.unknown()),
  papers: z.array(PaperRecordSchema),
  bridges: z.array(BridgeRecordSchema),
});
export type ExplorerDataset = z.infer<typeof ExplorerDatasetSchema>;

export const ExplorerResponseSchema = ExplorerDatasetSchema;
export type ExplorerResponse = z.infer<typeof ExplorerResponseSchema>;

export const LiveProbeItemSchema = z.strictObject({
  target: z.string(),
  freshness: z.enum(["live", "pinned_baseline"]),
  http_status: z.number().int().min(0),
  ttfb_ms: z.number().int().min(0),
  observed_title_count: z.number().int().nullable(),
  paper_count: z.number().int().nullable(),
});
export type LiveProbeItem = z.infer<typeof LiveProbeItemSchema>;

export const LiveDeltaResponseSchema = z.strictObject({
  checked_utc: z.string().datetime(),
  freshness: z.enum(["live", "pinned_baseline"]),
  probes: z.array(LiveProbeItemSchema),
});
export type LiveDeltaResponse = z.infer<typeof LiveDeltaResponseSchema>;

export const WebForensicsSnapshotSchema = z.strictObject({
  target_origin: z.string(),
  checked_utc: z.string(),
  freshness: z.enum(["live", "pinned_baseline", "pinned_snapshot"]),
  http_status: z.number().int().min(0),
  ttfb_ms: z.number().int().min(0),
  tls_cipher: z.string().nullable(),
  payload_bytes: z.number().int().min(0).nullable(),
  headers: z.record(z.string(), z.union([z.string(), z.boolean(), z.null()])),
  seo_flags: z.record(z.string(), z.boolean()),
  countries_status: z.number().int().nullable(),
});
export type WebForensicsSnapshot = z.infer<typeof WebForensicsSnapshotSchema>;

export const WebForensicsBaselineSchema = z.object({
  checked_utc: z.string(),
  capture_policy: z.string(),
  origins: z.array(WebForensicsSnapshotSchema),
  routes: z.array(z.record(z.string(), z.unknown())),
});
export type WebForensicsBaseline = z.infer<typeof WebForensicsBaselineSchema>;

export const WebForensicsResponseSchema = z.strictObject({
  checked_utc: z.string(),
  freshness: z.enum(["live", "pinned_baseline"]),
  origins: z.array(WebForensicsSnapshotSchema),
  routes: z.array(z.record(z.string(), z.unknown())).optional(),
});
export type WebForensicsResponse = z.infer<typeof WebForensicsResponseSchema>;

// ---------------------------------------------------------------------------
// API Query Parameter Schemas
// ---------------------------------------------------------------------------

export const ScorecardQuerySchema = z.strictObject({
  wA: strictQueryInt(0, 100).optional(),
  wF: strictQueryInt(0, 100).optional(),
  wR: strictQueryInt(0, 100).optional(),
  wC: strictQueryInt(0, 100).optional(),
});

export const SolversQuerySchema = z.strictObject({
  view: z.enum(["table", "scatter"]).default("table"),
  page: strictQueryInt(1, 2000).default(1),
  limit: strictQueryInt(1, 100).default(50),
  sort: z
    .enum(["rank", "official_points", "confirmed_research", "flagged_rate_bps", "total_prs"])
    .default("rank"),
  order: z.enum(["asc", "desc"]).optional(),
  dir: z.enum(["asc", "desc"]).optional(),
  q: SafeSearchQuerySchema.default(""),
});

const R7ClassFilterSchema = z.enum(["all", ...R7_CLASSES]);

export const AuditQuerySchema = z
  .strictObject({
    domain: z.enum(["all", "math_formal", "cyber_web"]).default("all"),
    class: R7ClassFilterSchema.optional(),
    r7_class: R7ClassFilterSchema.optional(),
    severity: z.enum(["all", "critical", "high", "medium"]).default("all"),
    q: SafeSearchQuerySchema.default(""),
  })
  .refine(
    (data) =>
      !(
        data.class !== undefined &&
        data.r7_class !== undefined &&
        data.class !== data.r7_class
      ),
    { message: "Conflicting class and r7_class filters", path: ["r7_class"] },
  );

export const ExplorerQuerySchema = z.strictObject({
  tier: z.enum(["all", "tier1", "tier2", "bridges"]).default("all"),
  q: SafeSearchQuerySchema.default(""),
});

export const LtsErrataQuerySchema = z.strictObject({
  category: z.enum(["all", ...ERRATA_CATEGORIES]).default("all"),
  kind: z.enum(["all", "review_report", "infra_bug"]).default("all"),
  q: SafeSearchQuerySchema.default(""),
});

/**
 * Extracts only the specified query parameter keys present in URLSearchParams.
 */
export function pickSearchParams(
  searchParams: URLSearchParams,
  allowedKeys: readonly string[],
): Record<string, string> {
  const out: Record<string, string> = {};
  for (const key of allowedKeys) {
    const val = searchParams.get(key);
    if (val !== null) {
      out[key] = val;
    }
  }
  return out;
}
