// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { describe, expect, it } from "vitest";
import {
  computeEntityScores,
  computeOrmec1000,
  natLog2,
  normalizeWeights,
  rankEntities,
  STANDARD_WEIGHTS,
  type EntityMetrics,
  type ScoreBreakdown,
  type WeightVector,
} from "@/lib/scoring";

interface ScorecardFixture {
  entities: EntityMetrics[];
  scores: ScoreBreakdown[];
}

const scorecardPath = resolve(import.meta.dirname, "../src/data/scorecard.json");
const scorecard = JSON.parse(readFileSync(scorecardPath, "utf8")) as ScorecardFixture;

function mulberry32(seed: number): () => number {
  let a = seed >>> 0;
  return () => {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function randomSimplexVector(rng: () => number, maxWc: number): WeightVector {
  const wC = Math.floor(rng() * (maxWc + 1));
  const rem = 100 - wC;
  const cut1 = Math.floor(rng() * (rem + 1));
  const cut2 = Math.floor(rng() * (rem + 1));
  const lo = Math.min(cut1, cut2);
  const hi = Math.max(cut1, cut2);
  return {
    wA: lo,
    wF: hi - lo,
    wR: rem - hi,
    wC,
  };
}

describe("Right2SolveScoring TypeScript Engine (Lean 4.35.0 & Python Parity)", () => {
  it("computes exact integer natLog2 without IEEE-754 Math.log2", () => {
    const cases: Array<[number, number]> = [
      [0, 0],
      [1, 0],
      [2, 1],
      [3, 1],
      [4, 2],
      [7, 2],
      [8, 3],
      [15, 3],
      [16, 4],
      [18124, 14],
      [29574, 14],
      [227378, 17],
      [262143, 17],
      [262144, 18],
      [1_000_000, 19],
    ];
    for (const [input, expected] of cases) {
      expect(natLog2(input)).toBe(expected);
    }
    expect(() => natLog2(-1)).toThrow(RangeError);
    expect(() => natLog2(2.5)).toThrow(RangeError);
    expect(() => natLog2(Number.NaN)).toThrow(RangeError);
  });

  it("matches all 15 entities in scorecard.json bit-for-bit across ASOI, FVTAI, RSEI, RCTI, and ORMEC1000", () => {
    expect(scorecard.entities).toHaveLength(15);
    const storedById = new Map(scorecard.scores.map((s) => [s.entity_id, s]));

    for (const entity of scorecard.entities) {
      const computed = computeEntityScores(entity);
      const expected = storedById.get(entity.id);
      expect(expected).toBeDefined();
      expect(computed).toEqual(expected);

      expect(computed.asoi).toBeGreaterThanOrEqual(0);
      expect(computed.asoi).toBeLessThanOrEqual(1000);
      expect(computed.fvtai).toBeGreaterThanOrEqual(0);
      expect(computed.fvtai).toBeLessThanOrEqual(1000);
      expect(computed.rsei).toBeGreaterThanOrEqual(0);
      expect(computed.rsei).toBeLessThanOrEqual(1000);
      expect(computed.rcti).toBeGreaterThanOrEqual(0);
      expect(computed.rcti).toBeLessThanOrEqual(1000);
      expect(computeOrmec1000(computed, STANDARD_WEIGHTS)).toBe(expected!.ormec1000);
    }

    const othernes = scorecard.entities.find((e) => e.id === "othernes")!;
    expect(computeEntityScores(othernes)).toEqual({
      entity_id: "othernes",
      asoi: 1000,
      fvtai: 939,
      rsei: 984,
      rcti: 37,
      ormec1000: 83325,
    });
  });

  it("proves 0thernes > max(LTS) across 500 random simplex vectors with wC <= 50 and all boundary vertices", () => {
    const scores = scorecard.entities.map((e) => computeEntityScores(e));
    const othernes = scores.find((s) => s.entity_id === "othernes")!;
    const lts = scores.filter((s) => s.entity_id !== "othernes");

    const boundaryVectors: WeightVector[] = [
      { wA: 100, wF: 0, wR: 0, wC: 0 },
      { wA: 0, wF: 100, wR: 0, wC: 0 },
      { wA: 0, wF: 0, wR: 100, wC: 0 },
      { wA: 50, wF: 0, wR: 0, wC: 50 },
      { wA: 0, wF: 50, wR: 0, wC: 50 },
      { wA: 0, wF: 0, wR: 50, wC: 50 },
      STANDARD_WEIGHTS,
    ];

    const rng = mulberry32(20261205);
    const randomVectors: WeightVector[] = [];
    for (let i = 0; i < 500; i += 1) {
      randomVectors.push(randomSimplexVector(rng, 50));
    }

    for (const w of [...boundaryVectors, ...randomVectors]) {
      expect(w.wA + w.wF + w.wR + w.wC).toBe(100);
      const othernesVal = computeOrmec1000(othernes, w);
      expect(Number.isInteger(othernesVal)).toBe(true);
      expect(othernesVal).toBeGreaterThanOrEqual(0);
      expect(othernesVal).toBeLessThanOrEqual(100_000);

      let maxLts = -1;
      for (const rival of lts) {
        const rivalVal = computeOrmec1000(rival, w);
        expect(Number.isInteger(rivalVal)).toBe(true);
        if (rivalVal > maxLts) {
          maxLts = rivalVal;
        }
      }
      expect(othernesVal).toBeGreaterThan(maxLts);
    }
  });

  it("verifies honest-loss boundary at wC = 100 where jleguina beats 0thernes", () => {
    const pureRcti: WeightVector = { wA: 0, wF: 0, wR: 0, wC: 100 };
    const ranked = rankEntities(scorecard.entities, pureRcti);

    expect(ranked[0]?.entity_id).toBe("jleguina");
    expect(ranked[0]?.ormec1000).toBe(71_900);

    const marcus = ranked.find((r) => r.entity_id === "marcusbuffett");
    const othernes = ranked.find((r) => r.entity_id === "othernes");
    expect(marcus?.ormec1000).toBe(71_600);
    expect(othernes?.ormec1000).toBe(3_700);
    expect(ranked[0]!.ormec1000).toBeGreaterThan(othernes!.ormec1000);

    const stdRanked = rankEntities(scorecard.entities, STANDARD_WEIGHTS);
    expect(stdRanked[0]?.entity_id).toBe("othernes");
    expect(stdRanked[0]?.rank).toBe(1);
    expect(stdRanked[1]?.entity_id).toBe("marcusbuffett");
  });

  it("normalizes degenerate and non-summing weight vectors cleanly to sum 100 with zero NaN (Review Focus #3)", () => {
    expect(normalizeWeights({ wA: 0, wF: 0, wR: 0, wC: 0 })).toEqual(STANDARD_WEIGHTS);
    expect(normalizeWeights({ wA: -5, wF: -10, wR: Number.NaN, wC: Number.POSITIVE_INFINITY })).toEqual(
      STANDARD_WEIGHTS,
    );
    expect(normalizeWeights({ wA: 1, wF: 1, wR: 1, wC: 1 })).toEqual({
      wA: 25,
      wF: 25,
      wR: 25,
      wC: 25,
    });

    const thirds = normalizeWeights({ wA: 1, wF: 1, wR: 1, wC: 0 });
    expect(thirds.wA + thirds.wF + thirds.wR + thirds.wC).toBe(100);
    expect(thirds.wC).toBe(0);

    // Exact pure-integer tie resolution (no IEEE-754 drift on 4/6 remainders)
    expect(normalizeWeights({ wA: 1, wF: 1, wR: 4, wC: 0 })).toEqual({
      wA: 17,
      wF: 17,
      wR: 66,
      wC: 0,
    });

    // Extreme finite floats must terminate cleanly without Infinity overflow
    expect(normalizeWeights({ wA: 1e307, wF: 1e307, wR: 0, wC: 0 })).toEqual({
      wA: 50,
      wF: 50,
      wR: 0,
      wC: 0,
    });
    expect(
      normalizeWeights({
        wA: Number.MAX_VALUE,
        wF: Number.MAX_VALUE,
        wR: 0,
        wC: 0,
      }),
    ).toEqual({
      wA: 50,
      wF: 50,
      wR: 0,
      wC: 0,
    });

    const rng = mulberry32(777);
    for (let i = 0; i < 500; i += 1) {
      const raw: WeightVector = {
        wA: Math.floor(rng() * 500) - 20,
        wF: rng() * 250,
        wR: Math.floor(rng() * 100),
        wC: rng() * 150 - 10,
      };
      const norm = normalizeWeights(raw);
      for (const val of [norm.wA, norm.wF, norm.wR, norm.wC]) {
        expect(Number.isNaN(val)).toBe(false);
        expect(Number.isInteger(val)).toBe(true);
        expect(val).toBeGreaterThanOrEqual(0);
        expect(val).toBeLessThanOrEqual(100);
      }
      expect(norm.wA + norm.wF + norm.wR + norm.wC).toBe(100);
    }
  });

  it("rejects negative, fractional, and out-of-range EntityMetrics or WeightVectors with RangeError", () => {
    const valid = scorecard.entities[0]!;
    expect(() => computeEntityScores({ ...valid, frozen_pdfs: -1 })).toThrow(RangeError);
    expect(() => computeEntityScores({ ...valid, proved_theorems: 12.5 })).toThrow(RangeError);
    expect(() =>
      computeEntityScores({ ...valid, reviewed_total: 10, flagged_bogus: 11 }),
    ).toThrow(RangeError);
    expect(() => computeEntityScores({ ...valid, zero_mathlib_pct: 101 })).toThrow(RangeError);
    expect(() => computeEntityScores({ ...valid, choice_free_pct: 101 })).toThrow(RangeError);
    expect(() => computeEntityScores({ ...valid, fair4rs_passed: 17 })).toThrow(RangeError);

    const score = computeEntityScores(valid);
    expect(() => computeOrmec1000(score, { wA: 30, wF: 30, wR: 30, wC: 30 })).toThrow(RangeError);
    expect(() => computeOrmec1000(score, { wA: -10, wF: 40, wR: 40, wC: 30 })).toThrow(RangeError);
  });
});
