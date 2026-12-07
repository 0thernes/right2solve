// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

export type VoiceMode = "arena" | "referee";

export const DEFAULT_VOICE_MODE: VoiceMode = "arena";

export function isVoiceMode(value: unknown): value is VoiceMode {
  return value === "arena" || value === "referee";
}

export interface HonestBoundariesCopy {
  readonly peerReviewNotice: string;
  readonly grandProblemsRetired: string;
  readonly keyMetricsInvariant: {
    readonly provedTheorems: string;
    readonly tier1Papers: string;
    readonly liveDois: string;
    readonly swhids: string;
    readonly uniqueR7Findings: string;
    readonly ltsNonConfirmedShare: string;
  };
  readonly ltsWins: readonly string[];
  readonly parityItems: readonly string[];
  readonly attributionNote: string;
}

export interface VoiceCopyDeck {
  readonly mode: VoiceMode;
  readonly badgeLabel: string;
  readonly toggleLabel: string;
  readonly hero: {
    readonly eyebrow: string;
    readonly headline: string;
    readonly subheadline: string;
    readonly primaryCta: string;
    readonly secondaryCta: string;
  };
  readonly kpiStrip: {
    readonly title: string;
    readonly subtitle: string;
  };
  readonly scorecard: {
    readonly eyebrow: string;
    readonly title: string;
    readonly subtitle: string;
    readonly winTag: string;
    readonly parityTag: string;
    readonly honestLossTag: string;
  };
  readonly ormecSimulator: {
    readonly title: string;
    readonly subtitle: string;
    readonly dominanceBadge: string;
    readonly honestSpeedBadge: string;
    readonly formulaNote: string;
  };
  readonly top25Xray: {
    readonly title: string;
    readonly subtitle: string;
    readonly scatterCaption: string;
  };
  readonly warRoom: {
    readonly eyebrow: string;
    readonly title: string;
    readonly subtitle: string;
    readonly defenseHeading: string;
  };
  readonly errata: {
    readonly eyebrow: string;
    readonly title: string;
    readonly subtitle: string;
    readonly monographsHeading: string;
  };
  readonly explorer: {
    readonly eyebrow: string;
    readonly title: string;
    readonly subtitle: string;
    readonly bridgesHeading: string;
  };
  readonly forensics: {
    readonly eyebrow: string;
    readonly title: string;
    readonly subtitle: string;
    readonly probeBanner: string;
  };
  readonly paper: {
    readonly eyebrow: string;
    readonly title: string;
    readonly subtitle: string;
    readonly downloadCta: string;
  };
  readonly verify: {
    readonly eyebrow: string;
    readonly title: string;
    readonly subtitle: string;
    readonly axiomHeading: string;
  };
  readonly honestBoundaries: HonestBoundariesCopy;
}

/**
 * Shared verbatim epistemic boundaries — identical byte-for-byte in Arena and Referee modes.
 */
export const SHARED_HONEST_BOUNDARIES: HonestBoundariesCopy = Object.freeze({
  peerReviewNotice: "Independent scientific & forensic audit — not peer reviewed",
  grandProblemsRetired: "0 / 2,000",
  keyMetricsInvariant: Object.freeze({
    provedTheorems: "227,377",
    tier1Papers: "40",
    liveDois: "34",
    swhids: "57 / 57",
    uniqueR7Findings: "52",
    ltsNonConfirmedShare: "87.2%",
  }),
  ltsWins: Object.freeze([
    "Raw 9-day external catalog PR throughput: marcusbuffett (2,027 PRs) and Genbox (1,461 PRs) vs 0thernes (120 ledger items); at wC = 100 pure RCTI, jleguina (71.9) and marcusbuffett (71.6) strictly beat 0thernes (3.7).",
    "Crowd contributor scale: 5,705 joined contributors and 1,237 unique solvers vs a single independent researcher.",
    "External OEIS sequence sweeps (jleguina: 586 confirmed OEIS solves vs 0) and MathOverflow/MSE forum Q&A sweeps (connoranderson: 38 vs 0).",
    "Confirmed Erdős catalog variants: 11 confirmed variants on lefttosolve.com vs 0 Clay/Mega-Atlas grand problems retired.",
    "wiki.lefttosolve.com enforces a clean 10-directive Content-Security-Policy with X-Frame-Options: DENY and compact 6,803 B (6.6 KiB) shell HTML.",
  ]),
  parityItems: Object.freeze([
    "Official peer-reviewed journal acceptances: 0 on both sides (0thernes publishes archived preprints; lefttosolve.com lists 0 papers).",
    "Grand Millennium / Mega-Atlas problems retired: 0 / 2,000 on both sides.",
  ]),
  attributionNote:
    "Individual contributor statistics quote public lefttosolve.com /api/solved and open_review.json records verbatim. Clean high-signal researchers such as tatashbar and coracle-us hold 0.0% flagged defect rates.",
});

export const VOICE_COPY: Readonly<Record<VoiceMode, VoiceCopyDeck>> = Object.freeze({
  arena: {
    mode: "arena",
    badgeLabel: "ARENA / BROLY MODE",
    toggleLabel: "Switch to Referee Mode",
    hero: {
      eyebrow: "6 KERNELS VS 1 · 87.2% NOISE EXPOSED · ZERO-MATHLIB FORTRESS",
      headline: "Single-Kernel Proof Mill Audited at Kernel Level",
      subheadline:
        "227,377 public Lean 4.35.0 theorems across 6 independent kernels, 40 Tier-I papers, 34 live Zenodo DOIs, and 52 single-class Rule R7 forensic findings confronting lefttosolve.com on both mathematical rigor and production web security.",
      primaryCta: "Launch ORMEC Simulator",
      secondaryCta: "Enter Rule R7 War Room",
    },
    kpiStrip: {
      title: "Unified Dec 5 Telemetry Strip",
      subtitle:
        "SHA-256-locked production counters across Lean 4.35.0, Python exact rationals, and TypeScript integer arithmetic.",
    },
    scorecard: {
      eyebrow: "32-BENCHMARK ARENA MATRIX",
      title: "Head-to-Head Forensic Scorecard",
      subtitle:
        "Zero qualitative estimates: 25 decisive wins, 3 explicit parities, and 4 honest losses scored by one entity-blind pure-integer rubric.",
      winTag: "DOMINANT WIN",
      parityTag: "HONEST PARITY",
      honestLossTag: "HONEST LOSS (LTS WINS)",
    },
    ormecSimulator: {
      title: "Kernel-Proved ORMEC Dominance Simulator",
      subtitle:
        "Drag all four weight sliders freely. Lean 4.35.0 proves 0thernes beats every LTS leader across all 154,751 integer weight vectors with wC <= 50 — and hands the crown to jleguina at wC = 100.",
      dominanceBadge: "wC <= 50% -> KERNEL-PROVED 0THERNES DOMINANCE",
      honestSpeedBadge: "wC > 50% -> HONEST SPEED-MILL REGIME",
      formulaNote:
        "Pure integer tenths [0..1000] and thousandths [0..100000]; zero floating-point Math.log2, zero entity branches.",
    },
    top25Xray: {
      title: "Top-25 Leaderboard X-Ray & 1,237-Solver Signal Map",
      subtitle:
        "87.19% of 954,140 official LTS points come from pending, already-known, misstated, or partial step leaves — while clean researchers like tatashbar and coracle-us sit far below noise farmers.",
      scatterCaption:
        "Log-scale official points vs confirmed research solves across all 1,237 solvers (Top-25 + Research Top-10 named verbatim; long tail anonymized as solver_#NNNN).",
    },
    warRoom: {
      eyebrow: "DUAL 10-CLASS RULE R7 WAR ROOM",
      title: "52 Strictly Unique Forensic Findings",
      subtitle:
        "32 Mathematical/Formal/Governance defects + 20 passive Cyber/SRE/Web defects. Every finding carries exactly one Rule R7 class, a public anchor, and our mechanical counter-defense.",
      defenseHeading: "How right2solve.com / 0thernes Mechanically Prevents This",
    },
    errata: {
      eyebrow: "LIVE NON-PR AUDITOR LEDGER · @0THERNES ON LEFT TO SOLVE",
      title: "43 Live Disproof & Errata Issues Filed Against OMA",
      subtitle:
        "Zero pull requests, zero spam: 34 schema-validated Review reports and 9 checker/wiki/governance bug reports filed directly on lefttosolve2/open-math-agents, backed by 16 frozen 6-kernel monographs.",
      monographsHeading: "16 Frozen Publication PDFs & 6-Kernel Formal Errata Suites",
    },
    explorer: {
      eyebrow: "SOVEREIGN FRONTIER CORPUS",
      title: "40 Tier-I Papers, 17 Builds & 4 Sovereign LTS Bridges",
      subtitle:
        "Every theorem pinned to a 40-char git SHA, Software Heritage SWHID, and verifiable Zenodo DOI — zero empty /papers shells.",
      bridgesHeading: "Sovereign Cross-Verification Bridges Into LTS Targets",
    },
    forensics: {
      eyebrow: "PASSIVE CYBER, SRE & DEVSECOPS DIFF",
      title: "Grade A+ Counter-Architecture vs Live LTS Posture",
      subtitle:
        "Read-only public HTTP GET/HEAD audit comparing CSP, HSTS preload, COOP/CORP, /countries 404 regressions, payload budgets, and schema contracts.",
      probeBanner:
        "Strictly passive allowlisted GET probes capped at 64 KB and 5,000 ms; zero /api/desk or /api/verdict calls.",
    },
    paper: {
      eyebrow: "AMS-LATEX TECHNICAL MONOGRAPH",
      title: "Publication-Grade Forensic Audit Preprint",
      subtitle:
        "Compiled via Tectonic with zero overfull hboxes, verbatim Lean #print axioms, live-verified references, CRediT attribution, and transparent AI disclosure.",
      downloadCta: "Download Frozen PDF",
    },
    verify: {
      eyebrow: "TRUST NOTHING · REPLAY EVERYTHING",
      title: "Zero-Mathlib Lean 4.35.0 & SHA-256 Verification Locker",
      subtitle:
        "Inspect verbatim #print axioms ([propext, Quot.sound], zero Classical.choice), 6-kernel replay scripts, negative tamper tests, and clean-clone commands.",
      axiomHeading: "Verbatim Kernel Axiom Audit (Zero Classical.choice)",
    },
    honestBoundaries: SHARED_HONEST_BOUNDARIES,
  },
  referee: {
    mode: "referee",
    badgeLabel: "FIELDS / REFEREE MODE",
    toggleLabel: "Switch to Arena Mode",
    hero: {
      eyebrow: "INDEPENDENT SCIENTIFIC & FORENSIC BENCHMARK · DEC 5, 2026 BASELINE",
      headline: "Comparative Formal Verification & Web-Infrastructure Audit of lefttosolve.com",
      subheadline:
        "A reproducible, entity-blind evaluation comparing multi-kernel zero-Mathlib Lean 4.35.0 scholarship (227,377 declarations, 40 Tier-I preprints, 34 DOIs) against the single-kernel open-math-agents ledger and its production web stack.",
      primaryCta: "Inspect ORMEC Sensitivity Model",
      secondaryCta: "Review 52 Rule R7 Findings",
    },
    kpiStrip: {
      title: "Baseline Quantitative Summary (2026-12-05 UTC)",
      subtitle:
        "Deterministic metrics verified across Lean 4.35.0, Python exact fractions, and TypeScript integer arithmetic.",
    },
    scorecard: {
      eyebrow: "32-METRIC COMPARATIVE BENCHMARK MATRIX",
      title: "Structured Evaluation Across Formal, Provenance & Throughput Axes",
      subtitle:
        "Auditable binary checklists and primary ledger counts separating scholarly provenance, TCB assurance, and raw external catalog throughput (25 wins, 3 parities, 4 explicit losses).",
      winTag: "ADVANTAGE",
      parityTag: "PARITY",
      honestLossTag: "LOWER THROUGHPUT (LTS LEADS)",
    },
    ormecSimulator: {
      title: "Entity-Blind ORMEC Sensitivity Simplex",
      subtitle:
        "Interactive weight explorer backed by a constructive Lean 4.35.0 dominance proof over all 154,751 integer simplex vectors with wC <= 50 and an explicit boundary theorem at wC = 100.",
      dominanceBadge: "wC <= 50%: Formally Proved Dominance Region",
      honestSpeedBadge: "wC > 50%: Catalog-Throughput-Dominated Regime",
      formulaNote:
        "Evaluated uniformly for all 15 entities in exact integer arithmetic (tenths [0..1000], composite thousandths [0..100000]).",
    },
    top25Xray: {
      title: "Leaderboard Decomposition & 1,237-Contributor Telemetry",
      subtitle:
        "Disaggregating 954,140 awarded points by review state reveals 87.19% non-confirmed-open point share alongside low-defect research contributors such as tatashbar and coracle-us.",
      scatterCaption:
        "Distribution of official points against confirmed research resolutions across 1,237 contributors (Top-25 and Research Top-10 cited verbatim; ranks #26–#1,237 pseudonymized).",
    },
    warRoom: {
      eyebrow: "RULE R7 SINGLE-CLASS AUDIT TAXONOMY",
      title: "52 Deduplicated Technical Findings (32 Formal + 20 Web/SRE)",
      subtitle:
        "Each observation is assigned exactly one Build Standard Rule R7 category, anchored to a verifiable public file or HTTP response, and paired with an implemented mitigation.",
      defenseHeading: "Implemented Engineering Control in right2solve.com / 0thernes",
    },
    errata: {
      eyebrow: "NON-PR COMMUNITY REVIEW & ERRATA DISPATCH REGISTRY",
      title: "43 Verified GitHub Issues & 16 Frozen Companion Monographs",
      subtitle:
        "Complete live receipt ledger of non-PR review reports and infrastructure errata filed under @0thernes on lefttosolve2/open-math-agents, cross-linked to SHA-256-pinned Lean 4.35.0 manuscripts.",
      monographsHeading: "SHA-256-Pinned Companion Monographs & Formal Errata Archives",
    },
    explorer: {
      eyebrow: "ARCHIVAL REGISTRY EXPLORER",
      title: "Indexed Corpus: 40 Tier-I Preprints, 17 Builds & 4 Cross-Verification Bridges",
      subtitle:
        "Commit-pinned metadata synchronized with 0thernes-research-archive (commit faf49d4), Zenodo DOIs, and Software Heritage SWHIDs.",
      bridgesHeading: "Formal Cross-Verification Bridges Targeting Public LTS Statements",
    },
    forensics: {
      eyebrow: "PASSIVE HTTP, TLS & SRE COMPARISON",
      title: "Production Security Header, Latency & Discovery Posture",
      subtitle:
        "Non-intrusive passive HTTP GET/HEAD telemetry comparing security policies, error-route integrity, API payload budgets, and machine-readable metadata.",
      probeBanner:
        "Read-only allowlisted HTTP GET probes (64 KB cap, 5,000 ms timeout) merged with SHA-256-pinned offline TLS snapshots.",
    },
    paper: {
      eyebrow: "WORKING PAPER & REPRODUCIBILITY PACKAGE",
      title: "AMS-LaTeX Technical Report & Archival Artifacts",
      subtitle:
        "Full methodology, formal theorems, threats to validity, CRediT statement, AI-assistance disclosure, and BibTeX/CFF citation records.",
      downloadCta: "Download Archival PDF",
    },
    verify: {
      eyebrow: "INDEPENDENT REPLICATION & AXIOM AUDIT",
      title: "Machine-Checked Lean 4.35.0 Proofs & Cryptographic Manifests",
      subtitle:
        "Clean-clone verification commands, zero-Classical.choice axiom receipts, SHA-256 dataset digests, and negative tamper verification.",
      axiomHeading: "Verbatim Lean 4.35.0 Axiom Output ([propext, Quot.sound])",
    },
    honestBoundaries: SHARED_HONEST_BOUNDARIES,
  },
});
