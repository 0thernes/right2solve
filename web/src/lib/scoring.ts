// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

/**
 * Entity-blind pure-integer ORMEC scoring engine.
 *
 * Bit-for-bit identical to:
 * - Lean 4.35.0: `lean/Right2SolveScoring/Definitions.lean` (zero-Mathlib, zero Classical.choice)
 * - Python oracle: `scripts/verify_scoring_oracle.py` (`fractions.Fraction` exact cross-check)
 *
 * Uses zero floating-point `Math.log2` and strict integer floor division (`Math.floor(a / b)`).
 */

export interface EntityMetrics {
  id: string;
  name: string;
  role: string;
  frozen_pdfs: number;
  dois: number;
  swhids: number;
  has_orcid: boolean;
  confirmed_research: number;
  reviewed_total: number;
  flagged_bogus: number;
  independent_kernels: number;
  zero_mathlib_pct: number;
  choice_free_pct: number;
  proved_theorems: number;
  has_palomar_tamper: boolean;
  has_nonvacuity_adversarial: boolean;
  zero_native_custom_ax: boolean;
  auto_implicit_false: boolean;
  oracle_languages: number;
  has_slsa: boolean;
  has_rfc3161: boolean;
  has_ots: boolean;
  fair4rs_passed: number;
  has_claims_ledger: boolean;
  has_prereg_limits: boolean;
  raw_catalog_proofs: number;
  confirmed_oeis_forum: number;
  nine_day_prs: number;
}

export interface ScoreBreakdown {
  entity_id: string;
  asoi: number;
  fvtai: number;
  rsei: number;
  rcti: number;
  ormec1000: number;
}

export interface WeightVector {
  wA: number;
  wF: number;
  wR: number;
  wC: number;
}

export interface RankedEntity extends ScoreBreakdown {
  rank: number;
  name: string;
  role: string;
}

export const STANDARD_WEIGHTS: Readonly<WeightVector> = Object.freeze({
  wA: 30,
  wF: 30,
  wR: 25,
  wC: 15,
});

const NON_NEG_INT_FIELDS = [
  "frozen_pdfs",
  "dois",
  "swhids",
  "confirmed_research",
  "reviewed_total",
  "flagged_bogus",
  "independent_kernels",
  "zero_mathlib_pct",
  "choice_free_pct",
  "proved_theorems",
  "oracle_languages",
  "fair4rs_passed",
  "raw_catalog_proofs",
  "confirmed_oeis_forum",
  "nine_day_prs",
] as const;

function assertNonNegSafeInt(value: number, label: string): void {
  if (!Number.isSafeInteger(value) || value < 0) {
    throw new RangeError(`${label} must be a non-negative safe integer`);
  }
}

function validateEntityMetrics(m: EntityMetrics): void {
  for (const field of NON_NEG_INT_FIELDS) {
    assertNonNegSafeInt(m[field], field);
  }
  if (m.zero_mathlib_pct > 100) {
    throw new RangeError("zero_mathlib_pct exceeds upper bound 100");
  }
  if (m.choice_free_pct > 100) {
    throw new RangeError("choice_free_pct exceeds upper bound 100");
  }
  if (m.fair4rs_passed > 16) {
    throw new RangeError("fair4rs_passed exceeds upper bound 16");
  }
  if (m.flagged_bogus > m.reviewed_total) {
    throw new RangeError("flagged_bogus cannot exceed reviewed_total");
  }
}

/**
 * Exact integer parity with Lean 4.35.0 `Nat.log2` (0 for x <= 1, floor(log2(x)) for x >= 2).
 * Uses a pure integer loop with ZERO IEEE-754 `Math.log2`.
 */
export function natLog2(x: number): number {
  assertNonNegSafeInt(x, "x");
  let v = x;
  let r = 0;
  while (v > 1) {
    v = Math.floor(v / 2);
    r += 1;
  }
  return r;
}

/**
 * Computes entity-blind sub-indices in tenths [0..1000] and standard ORMEC_1000 [0..100000].
 */
export function computeEntityScores(m: EntityMetrics): ScoreBreakdown {
  validateEntityMetrics(m);

  const fidelityPts =
    m.reviewed_total === 0
      ? 0
      : Math.floor(((m.reviewed_total - m.flagged_bogus) * 200) / m.reviewed_total);

  const asoi =
    Math.min(250, m.frozen_pdfs * 25) +
    Math.min(100, m.dois * 10) +
    Math.min(100, m.swhids * 10) +
    (m.has_orcid ? 50 : 0) +
    Math.min(300, m.confirmed_research * 35) +
    fidelityPts;

  const fvtai =
    Math.min(250, m.independent_kernels * 42) +
    Math.floor((m.zero_mathlib_pct * 150) / 100) +
    Math.floor((m.choice_free_pct * 100) / 100) +
    Math.min(200, Math.floor((natLog2(m.proved_theorems + 1) * 200) / 18)) +
    (m.has_palomar_tamper ? 100 : 0) +
    (m.has_nonvacuity_adversarial ? 100 : 0) +
    (m.zero_native_custom_ax ? 50 : 0) +
    (m.auto_implicit_false ? 50 : 0);

  const rsei =
    Math.min(250, m.oracle_languages * 32) +
    (m.has_slsa ? 100 : 0) +
    (m.has_rfc3161 ? 75 : 0) +
    (m.has_ots ? 75 : 0) +
    Math.floor((m.fair4rs_passed * 250) / 16) +
    (m.has_claims_ledger ? 125 : 0) +
    (m.has_prereg_limits ? 125 : 0);

  const rcti =
    Math.min(400, Math.floor((m.raw_catalog_proofs * 400) / 2027)) +
    Math.min(350, Math.floor((m.confirmed_oeis_forum * 350) / 586)) +
    Math.min(250, Math.floor((m.nine_day_prs * 250) / 2027));

  const ormec1000 = computeOrmec1000({ asoi, fvtai, rsei, rcti }, STANDARD_WEIGHTS);

  return {
    entity_id: m.id,
    asoi,
    fvtai,
    rsei,
    rcti,
    ormec1000,
  };
}

/**
 * Computes weighted ORMEC in thousandths [0..100000] for valid integer weights summing to 100.
 */
export function computeOrmec1000(
  s: Pick<ScoreBreakdown, "asoi" | "fvtai" | "rsei" | "rcti">,
  w: WeightVector,
): number {
  assertNonNegSafeInt(w.wA, "wA");
  assertNonNegSafeInt(w.wF, "wF");
  assertNonNegSafeInt(w.wR, "wR");
  assertNonNegSafeInt(w.wC, "wC");
  if (w.wA + w.wF + w.wR + w.wC !== 100) {
    throw new RangeError("Weights must sum strictly to 100");
  }

  for (const [label, val] of [
    ["asoi", s.asoi],
    ["fvtai", s.fvtai],
    ["rsei", s.rsei],
    ["rcti", s.rcti],
  ] as const) {
    assertNonNegSafeInt(val, label);
    if (val > 1000) {
      throw new RangeError(`${label} must be in [0, 1000]`);
    }
  }

  return w.wA * s.asoi + w.wF * s.fvtai + w.wR * s.rsei + w.wC * s.rcti;
}

/**
 * Deterministically normalizes arbitrary/degenerate raw weight inputs to 4 non-negative
 * integers summing strictly to 100 via largest-remainder (Hamilton) apportionment.
 *
 * - Uses exact pure-integer arithmetic (`Math.floor((v * 100) / total)` and `(v * 100) % total`)
 *   whenever all cleaned inputs are safe integers with `total <= floor(MAX_SAFE_INTEGER / 100)`,
 *   eliminating IEEE-754 remainder drift on exact rational ties.
 * - Pre-scales huge or non-integer finite inputs by `maxVal` into `[0, 1]` before scaling to `100`
 *   so `Infinity` overflow is mathematically impossible.
 * - Falls back to `STANDARD_WEIGHTS` (30, 30, 25, 15) when all cleaned inputs are <= 0.
 */
export function normalizeWeights(raw: WeightVector): WeightVector {
  const keys = ["wA", "wF", "wR", "wC"] as const;
  const cleaned = keys.map((k) => {
    const val = raw[k];
    if (typeof val !== "number" || !Number.isFinite(val) || val <= 0) {
      return 0;
    }
    return val;
  });

  const maxVal = Math.max(cleaned[0]!, cleaned[1]!, cleaned[2]!, cleaned[3]!);
  if (!Number.isFinite(maxVal) || maxVal <= 0) {
    return { ...STANDARD_WEIGHTS };
  }

  const allSafeInts = cleaned.every((v) => Number.isSafeInteger(v));
  const rawSum = cleaned[0]! + cleaned[1]! + cleaned[2]! + cleaned[3]!;
  const maxExactIntTotal = Math.floor(Number.MAX_SAFE_INTEGER / 100);

  let floors: number[];
  let remainders: Array<{ idx: number; rem: number }>;

  if (allSafeInts && rawSum > 0 && rawSum <= maxExactIntTotal) {
    // Pure integer Hamilton apportionment — zero floating-point remainder drift
    floors = cleaned.map((v) => Math.floor((v * 100) / rawSum));
    remainders = cleaned.map((v, idx) => ({
      idx,
      rem: (v * 100) % rawSum,
    }));
  } else {
    // Pre-scale into [0, 1] by maxVal so scaledTotal is in [1, 4] and overflow is impossible
    const scaled = cleaned.map((v) => v / maxVal);
    const scaledTotal = scaled[0]! + scaled[1]! + scaled[2]! + scaled[3]!;
    if (!Number.isFinite(scaledTotal) || scaledTotal <= 0) {
      return { ...STANDARD_WEIGHTS };
    }
    const exact = scaled.map((v) => (v * 100) / scaledTotal);
    floors = exact.map((q) => Math.floor(q));
    remainders = exact.map((q, idx) => ({
      idx,
      rem: q - floors[idx]!,
    }));
  }

  const deficit = 100 - (floors[0]! + floors[1]! + floors[2]! + floors[3]!);
  remainders.sort((a, b) => {
    if (b.rem !== a.rem) {
      return b.rem - a.rem;
    }
    return a.idx - b.idx;
  });

  for (let i = 0; i < deficit && i < remainders.length; i += 1) {
    const target = remainders[i]!;
    floors[target.idx] = floors[target.idx]! + 1;
  }

  return {
    wA: floors[0]!,
    wF: floors[1]!,
    wR: floors[2]!,
    wC: floors[3]!,
  };
}

/**
 * Evaluates and deterministically ranks all entities under a valid integer WeightVector.
 */
export function rankEntities(
  entities: readonly EntityMetrics[],
  weights: WeightVector,
): RankedEntity[] {
  const scored = entities.map((e) => {
    const base = computeEntityScores(e);
    const ormec1000 = computeOrmec1000(base, weights);
    return {
      ...base,
      ormec1000,
      name: e.name,
      role: e.role,
    };
  });

  scored.sort((a, b) => {
    if (b.ormec1000 !== a.ormec1000) return b.ormec1000 - a.ormec1000;
    if (b.asoi !== a.asoi) return b.asoi - a.asoi;
    if (b.fvtai !== a.fvtai) return b.fvtai - a.fvtai;
    if (b.rsei !== a.rsei) return b.rsei - a.rsei;
    return a.entity_id.localeCompare(b.entity_id);
  });

  return scored.map((item, idx) => ({
    ...item,
    rank: idx + 1,
  }));
}
