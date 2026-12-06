// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import {
  BookOpen,
  CheckCircle2,
  Clock,
  Download,
  ExternalLink,
  FileText,
  Scale,
  ShieldCheck,
  Sparkles,
} from "lucide-react";
import type { Metadata } from "next";
import Link from "next/link";
import { HonestBoundaryBanner } from "@/components/hud/HonestBoundaryBanner";
import { SectionFrame } from "@/components/hud/SectionFrame";
import { VoicePageHeader } from "@/components/hud/VoicePageHeader";
import { CitationCopyBox } from "@/components/math/CitationCopyBox";
import { KaTeXFormula } from "@/components/math/KaTeXFormula";
import {
  checkWhitePaperPdfExists,
  getAuditData,
  getExplorerData,
  getScorecardData,
  WHITE_PAPER_PDF_PUBLIC_PATH,
} from "@/lib/data-loader";
import { buildPageMetadata } from "@/lib/metadata";

const SITE_URL = (process.env.SITE_URL ?? "https://right2solve.com").replace(/\/+$/, "");

export const metadata: Metadata = buildPageMetadata({
  title: "AMS-LaTeX White Paper Reader & Scholarly Hub",
  description:
    "Structured monograph overview of the right2solve forensic audit with self-hosted KaTeX equations (ORMEC_1000, a_triangle, Theta(C_25), AME(4,4)), Schema.org ScholarlyArticle metadata, BibTeX/CFF citations, CRediT roles, transparent AI disclosure, and frozen PDF status.",
  path: "/paper",
  ogTitle: "AMS-LaTeX White Paper Reader & Scholarly Hub | right2solve",
  ogDescription:
    "Entity-blind ORMEC dominance theorems, self-hosted KaTeX formal specifications, BibTeX/CFF citations, CRediT attribution, and AI-assistance disclosure.",
  type: "article",
});

/**
 * Compile-time static Schema.org ScholarlyArticle JSON-LD.
 * Escapes `<` per Next.js security guidance; zero user or upstream input.
 */
const SCHOLARLY_ARTICLE_JSON_LD = JSON.stringify({
  "@context": "https://schema.org",
  "@type": "ScholarlyArticle",
  "@id": `${SITE_URL}/paper#article`,
  headline:
    "right2solve: Entity-Blind Formal Benchmarking, Multi-Kernel Verification, and Passive Web/SRE Forensics of Automated Proof Mills",
  alternativeHeadline:
    "A Zero-Mathlib Lean 4.35.0 Formal Audit and 52-Finding Rule R7 Evaluation of lefttosolve.com",
  author: {
    "@type": "Person",
    name: "Alexander Stephen Donahue",
    alternateName: "0thernes",
    jobTitle: "Independent Researcher",
    homeLocation: {
      "@type": "Place",
      name: "Spokane, WA, USA",
    },
    identifier: "https://orcid.org/0009-0006-8168-9648",
    sameAs: [
      "https://orcid.org/0009-0006-8168-9648",
      "https://github.com/0thernes",
      "https://0thernes.art",
    ],
  },
  datePublished: "2026-12-05",
  inLanguage: "en",
  isAccessibleForFree: true,
  license: "https://creativecommons.org/licenses/by/4.0/",
  url: `${SITE_URL}/paper`,
  codeRepository: "https://github.com/0thernes/right2solve",
  creativeWorkStatus: "Preprint — Independent scientific & forensic audit — not peer reviewed",
  keywords: [
    "Lean 4",
    "formal verification",
    "zero-Mathlib",
    "multi-kernel verification",
    "automated theorem proving",
    "software engineering forensics",
    "Rule R7 taxonomy",
  ],
}).replaceAll("<", "\\u003c");

const CREDIT_ROLES = [
  "Conceptualization",
  "Methodology",
  "Formal Analysis",
  "Software",
  "Validation",
  "Data Curation",
  "Investigation",
  "Writing — Original Draft",
  "Writing — Review & Editing",
  "Visualization",
  "Project Administration",
] as const;

export default function PaperPage() {
  const scorecard = getScorecardData();
  const explorer = getExplorerData();
  const audit = getAuditData();
  const pdfReady = checkWhitePaperPdfExists();

  const provedTheorems = Number(scorecard.othernes_summary.proved_theorems ?? 227377);
  const tier1Papers = Number(scorecard.othernes_summary.tier1_papers ?? 40);
  const totalDois = Number(scorecard.othernes_summary.total_dois ?? 34);

  return (
    <main id="main" className="mx-auto max-w-7xl space-y-8 px-4 py-7 sm:px-6 sm:py-10">
      <script
        type="application/ld+json"
        dangerouslySetInnerHTML={{ __html: SCHOLARLY_ARTICLE_JSON_LD }}
      />

      {/* 1. Dual-Voice Scholarly Header */}
      <VoicePageHeader
        section="paper"
        variant="crimson"
        metaPills={[
          { label: "Author", value: scorecard.meta.author, tone: "steel" },
          { label: "ORCID", value: scorecard.meta.orcid, tone: "emerald" },
          { label: "License", value: "CC-BY-4.0 / Apache-2.0", tone: "steel" },
          { label: "Status", value: "Preprint (Not Peer Reviewed)", tone: "amber" },
          { label: "Grand Problems", value: scorecard.meta.grand_problems_retired, tone: "amber" },
        ]}
      />

      {/* 2. Server-Checked Frozen PDF & Artifact Card (Pre-Flight Ruling) */}
      <section
        aria-label="Frozen white paper PDF status"
        className={`rounded-lg border p-5 sm:p-6 ${
          pdfReady
            ? "border-[#10b981]/45 bg-[#10b981]/8"
            : "border-[#f59e0b]/40 bg-[#12121a]"
        }`}
      >
        <div className="flex flex-col justify-between gap-4 sm:flex-row sm:items-center">
          <div className="flex items-start gap-3">
            <span
              className={`mt-0.5 flex h-10 w-10 shrink-0 items-center justify-center rounded-md border ${
                pdfReady
                  ? "border-[#10b981]/50 bg-[#10b981]/15 text-[#34d399]"
                  : "border-[#f59e0b]/45 bg-[#f59e0b]/15 text-[#fbbf24]"
              }`}
            >
              {pdfReady ? (
                <FileText className="h-5 w-5" aria-hidden="true" />
              ) : (
                <Clock className="h-5 w-5" aria-hidden="true" />
              )}
            </span>

            <div className="space-y-1">
              <div className="flex flex-wrap items-center gap-2">
                <h2 className="font-display text-lg font-bold text-[#f5f2f0]">
                  Frozen AMS-LaTeX White Paper Monograph
                </h2>
                {pdfReady ? (
                  <span
                    data-testid="pdf-verified-badge"
                    className="inline-flex items-center gap-1 rounded border border-[#10b981]/50 bg-[#10b981]/15 px-2 py-0.5 font-mono text-[10px] font-bold text-[#34d399]"
                  >
                    <CheckCircle2 className="h-3 w-3" aria-hidden="true" />
                    <span>FROZEN PDF VERIFIED</span>
                  </span>
                ) : (
                  <span
                    data-testid="pdf-compiling-badge"
                    className="inline-flex items-center gap-1 rounded border border-[#f59e0b]/50 bg-[#f59e0b]/15 px-2 py-0.5 font-mono text-[10px] font-bold text-[#fbbf24]"
                  >
                    <Clock className="h-3 w-3" aria-hidden="true" />
                    <span>PDF Artifact Pending Build</span>
                  </span>
                )}
              </div>

              <p className="max-w-2xl text-xs leading-relaxed text-[#cbd5e1]">
                {pdfReady ? (
                  "Compiled via Tectonic AMS-LaTeX with zero overfull hboxes, verbatim Lean 4.35.0 #print axioms, SHA-256 dataset receipts, and full reference verification."
                ) : (
                  <>
                    The Tectonic AMS-LaTeX monograph (<code className="text-[#f5f2f0]">paper/main.tex</code> →{" "}
                    <code className="break-words text-[#f5f2f0]">
                      dist/Donahue_2026_right2solve_forensic_audit.pdf
                    </code>
                    ) is pending PDF build and SHA-256 verification. All mathematical equations,
                    theorems, datasets, and citation records below are live and synchronized.
                  </>
                )}
              </p>
            </div>
          </div>

          <div className="flex shrink-0 flex-wrap items-center gap-2">
            {pdfReady ? (
              <>
                <a
                  href={WHITE_PAPER_PDF_PUBLIC_PATH}
                  download="Donahue_2026_right2solve_forensic_audit.pdf"
                  className="inline-flex items-center gap-1.5 rounded border border-[#ff4d6d] bg-[#dc143c] px-4 py-2 font-mono text-xs font-bold text-[#ffffff] transition-colors hover:bg-[#ff1e38]"
                >
                  <Download className="h-3.5 w-3.5" aria-hidden="true" />
                  <span>Download Frozen PDF</span>
                </a>
                <a
                  href={WHITE_PAPER_PDF_PUBLIC_PATH}
                  target="_blank"
                  rel="noopener noreferrer"
                  className="inline-flex items-center gap-1.5 rounded border border-[#94a3b8]/35 bg-[#0b0b10] px-3.5 py-2 font-mono text-xs font-semibold text-[#f5f2f0] hover:border-[#ff4d6d]/60"
                >
                  <span>Preview in Tab</span>
                  <ExternalLink className="h-3.5 w-3.5" aria-hidden="true" />
                </a>
              </>
            ) : (
              <Link
                href="/verify"
                className="inline-flex items-center gap-1.5 rounded border border-[#10b981]/45 bg-[#10b981]/12 px-3.5 py-2 font-mono text-xs font-semibold text-[#34d399] hover:bg-[#10b981]/20"
              >
                <ShieldCheck className="h-3.5 w-3.5" aria-hidden="true" />
                <span>Inspect Lean 4.35.0 Proofs Now</span>
              </Link>
            )}
          </div>
        </div>
      </section>

      {/* 3. Abstract & Monograph Structure */}
      <SectionFrame
        id="abstract"
        eyebrow="STRUCTURED MONOGRAPH OVERVIEW"
        title="Abstract & Four-Pillar Research Architecture"
        subtitle="Independent scientific & forensic audit — not peer reviewed. Synchronized to the unified 2026-12-05 UTC baseline (0thernes-research-archive@faf49d4)."
      >
        <div className="space-y-5 text-sm leading-relaxed text-[#cbd5e1]">
          <p>
            Automated theorem-proving platforms promise rapid resolution of open mathematical
            problems, yet raw submission volume and single-kernel compilation counts can conceal
            severe epistemic, formal, and operational fragility. This paper presents an
            entity-blind, machine-checked comparative audit between the solo-operated{" "}
            <strong className="text-[#f5f2f0]">0thernes</strong> multi-kernel verification corpus (
            {provedTheorems.toLocaleString("en-US")} proved Lean 4.35.0 declarations, {tier1Papers}{" "}
            Tier-I preprints, {totalDois} live Zenodo DOIs, 57/57 Software Heritage SWHIDs, and 6
            independent verification kernels) and{" "}
            <strong className="text-[#f5f2f0]">lefttosolve.com</strong> (
            <code>open-math-agents</code>: 35,558 merged PRs, 954,140 awarded points, 1,237 unique
            solvers on Lean v4.33.1 + Mathlib).
          </p>

          <div className="grid gap-3 md:grid-cols-2 lg:grid-cols-4">
            {[
              {
                sec: "§1–§2 · Entity-Blind ORMEC Algebra",
                body: "Formalizes ASOI, FVTAI, RSEI, RCTI, and composite ORMEC_1000 in zero-Mathlib, zero-Classical.choice Lean 4.35.0, proving strict 0thernes dominance across all 154,751 integer simplex vectors with wC <= 50 and exact throughput reversal at wC = 100.",
              },
              {
                sec: "§3 · Ledger Conservation & Noise",
                body: "Mechanically verifies accounting conservation over all 35,558 PRs and 954,140 points, proving 87.19% non-confirmed-open point inflation, 94.5% arXiv non-novel/fail rate, and 100.0% Wikipedia non-novel/fail rate.",
              },
              {
                sec: "§4 · Frontier Results & Bridges",
                body: `Documents ${explorer.papers.filter((p) => p.tier === "tier1").length} Tier-I papers, 9 strict external open resolutions (including a_triangle, Theta(C_25), AME(4,4), and the Mazzotta 198 vs 202 erratum), and 4 commit-pinned LTS Lean bridges.`,
              },
              {
                sec: "§5 · Dual Rule R7 & Passive SRE",
                body: `Catalogs ${audit.total} strictly single-class Rule R7 findings (32 formal/math + 20 passive cyber/SRE), contrasts Grade A+ security headers against live origins, and credits LTS strengths explicitly.`,
              },
            ].map((item) => (
              <div
                key={item.sec}
                className="rounded-md border border-[#94a3b8]/20 bg-[#0b0b10] p-4"
              >
                <p className="font-mono text-[11px] font-bold text-[#ff4d6d]">{item.sec}</p>
                <p className="mt-2 text-xs leading-relaxed text-[#cbd5e1]">{item.body}</p>
              </div>
            ))}
          </div>
        </div>
      </SectionFrame>

      {/* 4. Formal Mathematical Specification (Self-Hosted KaTeX) */}
      <SectionFrame
        id="equations"
        eyebrow="SELF-HOSTED KATEX FORMAL SPECIFICATIONS"
        title="Entity-Blind ORMEC_1000 Equations & Dominance Theorems"
        subtitle="Zero third-party font or script CDNs. Every equation below maps 1-to-1 to lean/Right2SolveScoring/Definitions.lean, scripts/verify_scoring_oracle.py, and web/src/lib/scoring.ts."
        badge="100% BIT-EXACT PARITY"
      >
        <div className="space-y-4">
          <div className="grid gap-4 lg:grid-cols-2">
            <KaTeXFormula id="ormec_composite" />
            <KaTeXFormula id="ormec_integer" />
          </div>

          <div className="grid gap-4 lg:grid-cols-2">
            <KaTeXFormula id="asoi_def" />
            <KaTeXFormula id="fvtai_def" />
            <KaTeXFormula id="rsei_def" />
            <KaTeXFormula id="rcti_def" />
          </div>

          <div className="grid gap-4 lg:grid-cols-2">
            <KaTeXFormula id="simplex_cardinality" />
            <KaTeXFormula id="dominance_theorem" />
            <KaTeXFormula id="honest_crossover" />
            <KaTeXFormula id="noise_share" />
          </div>
        </div>
      </SectionFrame>

      {/* 5. Selected Sovereign Corpus Frontier Equations */}
      <SectionFrame
        id="frontier-math"
        eyebrow="SELECTED KERNEL-CHECKED FRONTIER FORMULAS"
        title="Verified Mathematical Anchors Across the 0thernes Corpus"
        subtitle="Exact statements verified in RESULTS_LEDGER.json and commit-pinned Lean 4.35.0 repositories (explicitly noting where general conjectures remain open)."
      >
        <div className="grid gap-4 lg:grid-cols-2">
          <div className="space-y-2">
            <KaTeXFormula id="banic_elezovic" />
            <p className="px-1 font-mono text-[11px] text-[#94a3b8]">
              0TH-2026-006 (DOI 10.5281/zenodo.24618574, PALOMAR-2026-12-03-000002) — proved Nov 20 —
              12 calendar days prior to LTS Dec 2 merge; bridged definitionally via
              LTSArxiv261017046Bridge.lean.
            </p>
          </div>

          <div className="space-y-2">
            <KaTeXFormula id="shannon_c25" />
            <p className="px-1 font-mono text-[11px] text-[#94a3b8]">
              0TH-2026-016 (DOI 10.5281/zenodo.24618602, PALOMAR-2026-12-04-000017) — lower bound
              only; exact Shannon capacity of odd cycles C_n remains open for every odd n &gt;= 7.
            </p>
          </div>

          <div className="space-y-2">
            <KaTeXFormula id="ame_4_4_cnot" />
            <p className="px-1 font-mono text-[11px] text-[#94a3b8]">
              0TH-2026-034 (DOI 10.5281/zenodo.24851222) — zero-Mathlib, zero-Classical.choice Lean
              4.35.0 proof paired with 42,437 pure-RUP LRAT no-go theorems &amp; OQP35Bridge.
            </p>
          </div>

          <div className="space-y-2">
            <KaTeXFormula id="mazzotta_erratum" />
            <p className="px-1 font-mono text-[11px] text-[#94a3b8]">
              0TH-2026-036 (DOI 10.5281/zenodo.24851228) — published literature erratum correcting
              Mazzotta (2020 App. B; 2025 Comm. Math. 33(3) Sec. 1) order-3 Pentagon enumeration.
            </p>
          </div>
        </div>
      </SectionFrame>

      {/* 6. Machine-Readable Citations (BibTeX / CFF / Plain) */}
      <SectionFrame
        id="cite"
        eyebrow="SCHOLARLY CITATION METADATA"
        title="BibTeX, CITATION.cff & Plain Academic Citation"
        subtitle="Attribution strictly names Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)."
      >
        <CitationCopyBox />
      </SectionFrame>

      {/* 7. CRediT Author Roles & Transparent AI-Assistance Disclosure */}
      <SectionFrame
        id="disclosure"
        eyebrow="PLAYBOOK V1.3 TRANSPARENCY & ATTRIBUTION"
        title="CRediT Author Roles & Transparent AI-Assistance Disclosure"
        subtitle="Full provenance separating human research direction from automated LLM engineering assistance."
      >
        <div className="grid gap-5 lg:grid-cols-2">
          <div className="rounded-md border border-[#94a3b8]/20 bg-[#0b0b10] p-4">
            <h3 className="flex items-center gap-2 font-mono text-xs font-bold uppercase tracking-wider text-[#ff4d6d]">
              <BookOpen className="h-4 w-4" aria-hidden="true" />
              <span>CRediT Taxonomy — Alexander Stephen Donahue</span>
            </h3>
            <p className="mt-2 text-xs text-[#94a3b8]">
              Solo author and responsible maintainer (ORCID{" "}
              <a
                href="https://orcid.org/0009-0006-8168-9648"
                target="_blank"
                rel="noopener noreferrer"
                className="text-[#f5f2f0] hover:text-[#ff4d6d] hover:underline"
              >
                0009-0006-8168-9648
              </a>
              ):
            </p>
            <div className="mt-3 flex flex-wrap gap-1.5">
              {CREDIT_ROLES.map((role) => (
                <span
                  key={role}
                  className="rounded border border-[#94a3b8]/25 bg-[#12121a] px-2.5 py-1 font-mono text-[11px] text-[#cbd5e1]"
                >
                  {role}
                </span>
              ))}
            </div>
          </div>

          <div className="rounded-md border border-[#38bdf8]/35 bg-[#0b0b10] p-4">
            <h3 className="flex items-center gap-2 font-mono text-xs font-bold uppercase tracking-wider text-[#38bdf8]">
              <Sparkles className="h-4 w-4" aria-hidden="true" />
              <span>Transparent AI-Assistance Disclosure</span>
            </h3>
            <p className="mt-2 text-xs leading-relaxed text-[#cbd5e1]">
              Large language models (Claude and Gemini operating inside the Antigravity coding
              environment) assisted with zero-Mathlib Lean 4.35.0 proof engineering, Python exact
              rational verification scripts, Next.js / TypeScript implementation, and editorial
              drafting under continuous direction and audit review by Alexander Stephen Donahue.
            </p>
            <p className="mt-2 text-xs leading-relaxed text-[#94a3b8]">
              No quantitative or formal claim rests on LLM assertion: every scoring theorem is
              independently kernel-checked across Lean 4.35.0, Python <code>fractions.Fraction</code>
              , TypeScript Vitest suites, and Playwright E2E checks. The human author retains full
              intellectual responsibility for methodology, epistemic boundaries, and any remaining
              errors.
            </p>
          </div>
        </div>
      </SectionFrame>

      {/* 8. Honest Limitations & Threats to Validity */}
      <SectionFrame
        id="limitations"
        eyebrow="THREATS TO VALIDITY & HONEST LIMITATIONS"
        title="Scope Boundaries & Non-Peer-Reviewed Status"
        variant="subtle"
      >
        <div className="mb-4 grid gap-3 md:grid-cols-3">
          {[
            {
              label: "External Peer Review",
              body: "Neither this monograph nor the audited 0thernes preprints or lefttosolve.com PRs have undergone formal anonymous journal peer review.",
            },
            {
              label: "Temporal Snapshot Drift",
              body: "All quantitative baseline tables are pinned to 2026-12-05T05:35:27Z; lefttosolve.com may subsequently remediate HTTP headers, /countries, or review backlogs (tracked passively by /api/live-delta).",
            },
            {
              label: "Rubric Sensitivity",
              body: "ORMEC reflects an explicit multi-axis preference for scholarly rigor and multi-kernel TCB assurance; evaluators prioritizing pure raw catalog throughput (wC > 50%) should weight RCTI accordingly.",
            },
          ].map((lim) => (
            <div
              key={lim.label}
              className="rounded border border-[#94a3b8]/20 bg-[#050507] p-3.5 text-xs"
            >
              <p className="flex items-center gap-1.5 font-mono text-[11px] font-bold text-[#fbbf24]">
                <Scale className="h-3.5 w-3.5 shrink-0" aria-hidden="true" />
                <span>{lim.label}</span>
              </p>
              <p className="mt-1.5 leading-relaxed text-[#cbd5e1]">{lim.body}</p>
            </div>
          ))}
        </div>

        <HonestBoundaryBanner defaultExpanded />
      </SectionFrame>
    </main>
  );
}
