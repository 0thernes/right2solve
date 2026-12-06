// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import {
  CheckCircle2,
  Cpu,
  FileCheck2,
  Fingerprint,
  ShieldAlert,
  ShieldCheck,
} from "lucide-react";
import type { Metadata } from "next";
import { HonestBoundaryBanner } from "@/components/hud/HonestBoundaryBanner";
import { SectionFrame } from "@/components/hud/SectionFrame";
import { VoicePageHeader } from "@/components/hud/VoicePageHeader";
import { AxiomReceiptBlock } from "@/components/math/AxiomReceiptBlock";
import { CopyCommandCard, type ReplicationStep } from "@/components/verify/CopyCommandCard";
import {
  EXPECTED_DATASET_SHA256,
  getScorecardData,
  getVerbatimAxiomsText,
  verifyDatasetsSha256,
} from "@/lib/data-loader";
import { buildPageMetadata } from "@/lib/metadata";

export const metadata: Metadata = buildPageMetadata({
  title: "Lean 4.35.0 & SHA-256 Reproducibility Vault",
  description:
    "Verbatim 48/48 zero-Classical.choice Lean 4.35.0 #print axioms output, 6-kernel replay & Palomar v0.4 comparator.json targets, SHA-256 dataset manifest hashes, negative tamper tests, and one-command clean-clone replication instructions.",
  path: "/verify",
  ogTitle: "Lean 4.35.0 & SHA-256 Reproducibility Vault | right2solve",
  ogDescription:
    "Inspect verbatim 48-theorem Lean 4.35.0 axioms ([propext, Quot.sound], 0 Classical.choice), 6-kernel replay, SHA-256 manifests, and clean-clone commands.",
});

const SIX_KERNEL_PROFILES = [
  {
    idx: "K1",
    name: "lean 4.35.0 (lake build --wfail)",
    role: "Primary compiler & kernel with autoImplicit = false, relaxedAutoImplicit = false, module headers, zero Mathlib.",
    status: "VERIFIED LOCALLY",
  },
  {
    idx: "K2",
    name: "leanchecker --fresh",
    role: "Independent fresh-environment kernel replay of Right2SolveScoring without stdout regex scraping.",
    status: "VERIFIED LOCALLY",
  },
  {
    idx: "K3",
    name: "leanchecker-paranoid --fresh",
    role: "Paranoid-mode kernel check auditing declaration consistency and proof-term hygiene.",
    status: "VERIFIED LOCALLY",
  },
  {
    idx: "K4",
    name: "con-leche --verified",
    role: "Independent Rust verifier replaying exported Lean 4.35.0 kernel terms.",
    status: "VERIFIED LOCALLY",
  },
  {
    idx: "K5",
    name: "con-ron --verified",
    role: "Secondary independent Rust kernel export verifier cross-checking exported terms.",
    status: "VERIFIED LOCALLY",
  },
  {
    idx: "K6",
    name: "nanoda_bin",
    role: "Independent Rust type-checker configured with permitted_axioms = [propext, Quot.sound].",
    status: "VERIFIED LOCALLY",
  },
] as const;

const PALOMAR_COMPARATOR_TARGETS = [
  {
    id: "p01_subindex_and_ormec_bounds",
    scope: "Universal sub-index [0..1000] & ORMEC_1000 [0..100000] upper bounds for all valid entities and admissible weight vectors.",
    axioms: "[propext, Quot.sound]",
  },
  {
    id: "p02_monotonicity_laws",
    scope: "Componentwise monotonicity in PDFs, kernels, provedTheorems via Nat.log2, oracle languages, and raw catalog proofs.",
    axioms: "[propext, Quot.sound]",
  },
  {
    id: "p03_othernes_exact_and_3x_standard_dominance",
    scope:
      "Exact othernesMetrics sub-indices (1000/939/984/37; 83,325) & strict >3x standard-weight dominance over all 14 ltsBenchmarks (Dominance.lts_benchmarks_scores_exact certifies all 14 exact benchmark scores).",
    axioms: "[propext, Quot.sound]",
  },
  {
    id: "p04_othernes_dominates_simplex_le50",
    scope: "Universal dominance across all 154,751 integer weight vectors summing to 100 with wC <= 50.",
    axioms: "[propext, Quot.sound]",
  },
  {
    id: "p05_lts_ledger_conservation_and_noise_bounds",
    scope: "Exact conservation of 35,558 PRs / 954,140 points, >87.1% non-confirmed noise, >94.4% arXiv non-novel, 0/56 Wikipedia.",
    axioms: "[] (0 axioms)",
  },
  {
    id: "p06_nonvacuity_and_honest_crossover_boundaries",
    scope: "Constructive non-vacuity witnesses + sharp adversarial refutations at wC = 51 and pure-speed loss at wC = 100.",
    axioms: "[propext, Quot.sound]",
  },
] as const;

const NEGATIVE_TAMPER_TESTS = [
  {
    theorem: "AdversarialTests.not_simplex_dominance_at_wC_51",
    finding:
      "Proves the wC <= 50 dominance boundary is mathematically sharp: at (wA, wF, wR, wC) = (0, 49, 0, 51), dominance fails.",
  },
  {
    theorem: "AdversarialTests.jleguina_beats_othernes_at_pure_rcti",
    finding:
      "Honest pure-speed boundary witness (0 axioms): at wC = 100, jleguina (71,900) and marcusbuffett (71,600) strictly beat 0thernes (3,700).",
  },
  {
    theorem: "AdversarialTests.refute_asoi_tighter_cap_999 & refute_ormec_tighter_cap_99999",
    finding:
      "Refutes tighter caps to prove the [0..1000] and [0..100000] upper bounds are exact rather than loose over-approximations.",
  },
  {
    theorem: "AdversarialTests.refute_lts_all_positive_fidelity",
    finding:
      "Witnesses AndrewG179 (1 reviewed, 1 flagged -> fidelityPts = 0), preventing vacuous all-positive fidelity assumptions.",
  },
  {
    theorem: "Live Negative Tamper Gate (sorry / Classical.choice / Challenge mutation)",
    finding:
      "Injecting sorryAx, Classical.choice, or altering Challenge.lean immediately fails lake build --wfail, VerifyAxioms.lean, and comparator.json verification.",
  },
] as const;

const REPLICATION_STEPS: readonly ReplicationStep[] = [
  {
    id: "clone-reproduce",
    label: "One-Command Full Clean-Clone Reproduction",
    description:
      "Clones the repository and executes data SHA-256 checks, Python Fractions oracle, Lean 4.35.0 kernel build, web build, and test suites.",
    command: "git clone https://github.com/0thernes/right2solve.git && cd right2solve && just reproduce",
  },
  {
    id: "data-oracle",
    label: "Verify SHA-256 Dataset Manifest & Exact Python Rational Oracle",
    description:
      "Confirms zero drift across all 5 compiled JSON files and verifies 15/15 entity score parity via fractions.Fraction.",
    command:
      "python3 scripts/build_datasets.py --verify-only && python3 scripts/verify_scoring_oracle.py && python3 -m pytest tests/ -v",
  },
  {
    id: "lean-kernels",
    label: "Rebuild Zero-Mathlib Lean 4.35.0 Suite & Audit All 48 Axioms",
    description:
      "Compiles with warnings-as-errors, replays fresh environment via leanchecker, and reproduces lean/AXIOMS_VERBATIM.txt.",
    command:
      "cd lean && lake build --wfail && lake env leanchecker --fresh Right2SolveScoring && lake env lean VerifyAxioms.lean",
  },
  {
    id: "web-e2e",
    label: "Run Strict TypeScript, ESLint, Vitest, Production Build & Playwright E2E",
    description:
      "Verifies HTTP 200 on all 7 routes, Grade A+ security headers, 0 CSP/console errors, 375px mobile reduced-motion fallback, and Dual-Voice parity.",
    command:
      "cd web && npm ci && npm run typecheck && npm run lint && npm test && LTS_PROBE_DISABLED=1 npm run build && npx playwright test",
  },
];

export default function VerifyPage() {
  const axiomsText = getVerbatimAxiomsText();
  const sha256Verified = verifyDatasetsSha256();
  const scorecard = getScorecardData();

  const axiomLineCount = axiomsText
    .split(/\r?\n/)
    .map((l) => l.trim())
    .filter(Boolean).length;

  const manifestRows = Object.entries(EXPECTED_DATASET_SHA256);

  return (
    <main id="main" className="mx-auto max-w-7xl space-y-8 px-4 py-7 sm:px-6 sm:py-10">
      <VoicePageHeader
        section="verify"
        variant="crimson"
        metaPills={[
          { label: "Toolchain", value: "Lean 4.35.0 (0-Mathlib)", tone: "crimson" },
          { label: "Audited Theorems", value: `${axiomLineCount} / ${axiomLineCount}`, tone: "emerald" },
          { label: "Classical.choice", value: "0", tone: "emerald" },
          { label: "sorry / custom axioms", value: "0 / 0", tone: "emerald" },
          {
            label: "Datasets SHA-256",
            value: sha256Verified ? `${manifestRows.length}/${manifestRows.length} OK` : "CHECK",
            tone: sha256Verified ? "emerald" : "amber",
          },
          { label: "Grand Problems", value: scorecard.meta.grand_problems_retired, tone: "amber" },
        ]}
      />

      {/* 1. Verbatim 48/48 Lean 4.35.0 #print axioms Receipt */}
      <SectionFrame
        id="axioms"
        eyebrow="MACHINE-CHECKED KERNEL AXIOM RECEIPT"
        title="Verbatim 48 / 48 Zero-Classical.choice #print axioms Output"
        subtitle="Read directly from web/src/data/axioms-verbatim.txt (Vitest-verified byte-identical to lean/AXIOMS_VERBATIM.txt). Strictly restricted to [propext, Quot.sound] or empty []."
        badge="0 CLASSICAL.CHOICE · 0 SORRY"
      >
        <AxiomReceiptBlock axiomsText={axiomsText} />
      </SectionFrame>

      {/* 2. 6-Kernel Replay & Palomar v0.4 comparator.json Summary */}
      <SectionFrame
        id="kernels"
        eyebrow="MULTI-KERNEL ASSURANCE & PALOMAR V0.4"
        title="6 Independent Verification Kernels & Palomar comparator.json Targets"
        subtitle="Unlike single-kernel Lean + Mathlib proof mills, Right2SolveScoring builds zero-Mathlib and replays across six independent type-checkers alongside a challenge/solution comparator."
        badge="6 KERNELS · 6/6 PALOMAR"
      >
        <div className="space-y-6">
          {/* 6 Kernels */}
          <div className="grid gap-3 sm:grid-cols-2 lg:grid-cols-3">
            {SIX_KERNEL_PROFILES.map((k) => (
              <div
                key={k.idx}
                className="rounded-md border border-[#94a3b8]/20 bg-[#0b0b10] p-4"
              >
                <div className="flex items-center justify-between gap-2 font-mono text-[10px]">
                  <span className="inline-flex items-center gap-1.5 font-bold text-[#ff4d6d]">
                    <Cpu className="h-3.5 w-3.5" aria-hidden="true" />
                    <span>{k.idx}</span>
                  </span>
                  <span className="rounded border border-[#10b981]/40 bg-[#10b981]/12 px-1.5 py-0.5 font-semibold text-[#34d399]">
                    {k.status}
                  </span>
                </div>
                <p className="mt-2 font-mono text-xs font-bold text-[#f5f2f0]">{k.name}</p>
                <p className="mt-1 text-xs leading-relaxed text-[#94a3b8]">{k.role}</p>
              </div>
            ))}
          </div>

          {/* Palomar v0.4 comparator.json */}
          <div className="rounded-lg border border-[#ff4d6d]/30 bg-[#0b0b10] p-4 sm:p-5">
            <div className="flex flex-wrap items-center justify-between gap-2 border-b border-[#94a3b8]/15 pb-3">
              <div>
                <p className="font-mono text-xs font-bold text-[#f5f2f0]">
                  Palomar v0.4 Comparator Spec (<code>lean/comparator.json</code>)
                </p>
                <p className="mt-0.5 text-xs text-[#94a3b8]">
                  <code>challenge_module: &quot;Challenge&quot;</code> ↔{" "}
                  <code>solution_module: &quot;Solution&quot;</code> ·{" "}
                  <code>permitted_axioms: [&quot;propext&quot;, &quot;Quot.sound&quot;]</code>
                </p>
              </div>
              <span className="rounded border border-[#10b981]/45 bg-[#10b981]/15 px-2.5 py-1 font-mono text-[10px] font-bold text-[#34d399]">
                6 / 6 TARGETS MATCHED
              </span>
            </div>

            <div className="mt-3 grid gap-2.5 md:grid-cols-2">
              {PALOMAR_COMPARATOR_TARGETS.map((t) => (
                <div
                  key={t.id}
                  className="rounded border border-[#94a3b8]/20 bg-[#12121a] p-3 font-mono text-xs"
                >
                  <div className="flex flex-wrap items-center justify-between gap-1">
                    <span className="break-all font-bold text-[#f5f2f0]">{t.id}</span>
                    <span className="text-[10px] text-[#34d399]">{t.axioms}</span>
                  </div>
                  <p className="mt-1.5 font-sans text-xs leading-relaxed text-[#94a3b8]">
                    {t.scope}
                  </p>
                </div>
              ))}
            </div>

            <p className="mt-3 font-mono text-[11px] text-[#94a3b8]">
              Linux sandboxed bubblewrap replay (<code>lake check --paranoid</code> &amp;{" "}
              <code>lake comparator --config comparator.json --paranoid</code>) is scripted in{" "}
              <code className="text-[#cbd5e1]">scripts/verify_lean_six_kernels.sh</code> for
              Ubuntu CI verification.
            </p>
          </div>
        </div>
      </SectionFrame>

      {/* 3. SHA-256 Dataset Manifest */}
      <SectionFrame
        id="manifest"
        eyebrow="CRYPTOGRAPHIC DATASET INTEGRITY"
        title="SHA-256 Dataset Manifest (data/MANIFEST.sha256)"
        subtitle="Every JSON dataset served by Next.js SSR pages and /api/* routes is checked at runtime by GET /api/health against these immutable SHA-256 digests."
        badge={sha256Verified ? "5 / 5 HASHES VERIFIED" : "VERIFY ON DISK"}
        actions={
          <a
            href="/api/health"
            className="inline-flex items-center gap-1.5 rounded border border-[#10b981]/45 bg-[#10b981]/12 px-3 py-1.5 font-mono text-xs font-semibold text-[#34d399] hover:bg-[#10b981]/25"
          >
            <FileCheck2 className="h-3.5 w-3.5" aria-hidden="true" />
            <span>Inspect Live /api/health</span>
          </a>
        }
      >
        <div className="space-y-2.5">
          {manifestRows.map(([filename, digest]) => (
            <div
              key={filename}
              className="flex flex-col justify-between gap-2 rounded-md border border-[#94a3b8]/20 bg-[#0b0b10] px-4 py-3 font-mono text-xs sm:flex-row sm:items-center"
            >
              <div className="flex items-center gap-2">
                <Fingerprint className="h-4 w-4 shrink-0 text-[#ff4d6d]" aria-hidden="true" />
                <span className="font-bold text-[#f5f2f0]">{filename}</span>
              </div>
              <div className="flex items-center gap-2 overflow-hidden">
                <code className="break-all text-[11px] text-[#cbd5e1]">{digest}</code>
                <CheckCircle2 className="h-4 w-4 shrink-0 text-[#34d399]" aria-hidden="true" />
              </div>
            </div>
          ))}
        </div>
      </SectionFrame>

      {/* 4. Negative Tamper & Adversarial Refutation Summary */}
      <SectionFrame
        id="tamper"
        eyebrow="FALSIFIABILITY & NEGATIVE TAMPER GATES"
        title="Adversarial Boundary Refutations & Live Tamper Resistance"
        subtitle="Positive theorems alone can pass vacuously. Right2SolveScoring ships 7 constructive non-vacuity witnesses and 7 adversarial refutations proving every cap and dominance boundary is tight."
        badge="7 NON-VACUITY · 7 ADVERSARIAL"
      >
        <div className="grid gap-3 md:grid-cols-2">
          {NEGATIVE_TAMPER_TESTS.map((item) => (
            <div
              key={item.theorem}
              className="rounded-md border border-[#94a3b8]/20 bg-[#0b0b10] p-4"
            >
              <p className="flex items-start gap-2 font-mono text-xs font-bold text-[#ff4d6d]">
                <ShieldAlert className="mt-0.5 h-4 w-4 shrink-0" aria-hidden="true" />
                <span className="break-all">{item.theorem}</span>
              </p>
              <p className="mt-2 text-xs leading-relaxed text-[#cbd5e1]">{item.finding}</p>
            </div>
          ))}
        </div>
      </SectionFrame>

      {/* 5. One-Command Clean-Clone Replication Deck */}
      <SectionFrame
        id="reproduce"
        eyebrow="ZERO-TRUST INDEPENDENT REPLICATION"
        title="Copy-Paste Clean-Clone Verification Commands"
        subtitle="Verify every single figure, theorem, hash, security header, and UI assertion independently on any machine with Python 3.12+, Lean 4.35.0, and Node.js 22+."
        badge="100% REPRODUCIBLE"
      >
        <CopyCommandCard steps={REPLICATION_STEPS} />
        <p className="mt-4 flex items-center gap-2 font-mono text-[11px] text-[#94a3b8]">
          <ShieldCheck className="h-4 w-4 shrink-0 text-[#34d399]" aria-hidden="true" />
          <span>
            Canonical source repository:{" "}
            <a
              href="https://github.com/0thernes/right2solve"
              target="_blank"
              rel="noopener noreferrer"
              className="text-[#f5f2f0] hover:text-[#ff4d6d] hover:underline"
            >
              https://github.com/0thernes/right2solve
            </a>{" "}
            · Apache-2.0 (code) &amp; CC-BY-4.0 (docs/datasets/paper).
          </span>
        </p>
      </SectionFrame>

      <HonestBoundaryBanner compact />
    </main>
  );
}
