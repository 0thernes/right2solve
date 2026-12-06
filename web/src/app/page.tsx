// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Minimal Task 4 landing shell (replaced with full Executive Command Deck in Task 5/6).

import { getScorecardData } from "@/lib/data-loader";
import { VOICE_COPY } from "@/lib/voice";

export default function HomeShellPage() {
  const scorecard = getScorecardData();
  const copy = VOICE_COPY.arena;

  return (
    <main id="main">
      <h1>{copy.hero.headline}</h1>
      <p>{copy.hero.subheadline}</p>
      <p>{copy.honestBoundaries.peerReviewNotice}</p>
      <p>
        Entities verified: {scorecard.entities.length} · Benchmarks:{" "}
        {scorecard.benchmarks.length} · Grand problems retired:{" "}
        {copy.honestBoundaries.grandProblemsRetired}
      </p>
    </main>
  );
}
