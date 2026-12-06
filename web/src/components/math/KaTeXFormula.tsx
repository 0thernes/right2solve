// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import katex from "katex";

/**
 * Closed compile-time catalog of verified mathematical formulas.
 * Security invariant: KaTeXFormula NEVER accepts arbitrary user or upstream strings;
 * only closed FormulaId keys from this static constant table are permitted.
 */
export const FORMULAS = {
  ormec_composite: {
    label: "Entity-Blind ORMEC Composite",
    tex: String.raw`\mathrm{ORMEC}(e, w) = \frac{w_A \cdot \mathrm{ASOI}(e) + w_F \cdot \mathrm{FVTAI}(e) + w_R \cdot \mathrm{RSEI}(e) + w_C \cdot \mathrm{RCTI}(e)}{1000}`,
  },
  ormec_integer: {
    label: "Exact Integer Thousandths Form (Lean 4.35.0)",
    tex: String.raw`\mathrm{ORMEC}_{1000}(e, w) = w_A A(e) + w_F F(e) + w_R R(e) + w_C C(e) \in [0,\, 100\,000]`,
  },
  simplex_cardinality: {
    label: "Simplex Cardinality Over wC <= 50",
    tex: String.raw`\left|\Delta_{3}^{\le 50}\right| = \sum_{w_C = 0}^{50} \binom{100 - w_C + 2}{2} = 154\,751`,
  },
  dominance_theorem: {
    label: "Constructive Dominance Theorem (0 Classical.choice)",
    tex: String.raw`\forall\, w \in \Delta_{3}^{\le 50},\; \forall\, e \in E_{\mathrm{LTS}}:\quad \mathrm{ORMEC}_{1000}(\mathrm{0thernes}, w) > \mathrm{ORMEC}_{1000}(e, w)`,
  },
  honest_crossover: {
    label: "Honest Pure-Speed Boundary Theorem (wC = 100)",
    tex: String.raw`\begin{aligned}\mathrm{ORMEC}_{1000}(\mathrm{jleguina},\,(0,0,0,100)) &= 71\,900 \\ &> 3\,700 = \mathrm{ORMEC}_{1000}(\mathrm{0thernes},\,(0,0,0,100))\end{aligned}`,
  },
  asoi_def: {
    label: "ASOI — Archival Scholarly Output & Fidelity [0..1000]",
    tex: String.raw`\mathrm{ASOI}(e) = \min(250, 25 P) + \min(100, 10 D) + \min(100, 10 S) + 50\mathbf{1}_{\mathrm{ORCID}} + \min(300, 35 R_c) + \left\lfloor \frac{200(N_r - N_f)}{N_r} \right\rfloor`,
  },
  fvtai_def: {
    label: "FVTAI — Formal Verification & TCB Assurance [0..1000]",
    tex: String.raw`\mathrm{FVTAI}(e) = \min(250, 42 K) + \left\lfloor \frac{150 Z}{100} \right\rfloor + C_f + \min\!\left(200, \left\lfloor \frac{200\,\lfloor\log_2(T+1)\rfloor}{18} \right\rfloor\right) + B_{\mathrm{TCB}}`,
  },
  rsei_def: {
    label: "RSEI — Reproducibility & Supply-Chain Integrity [0..1000]",
    tex: String.raw`\mathrm{RSEI}(e) = \min(250, 32 L) + 100\mathbf{1}_{\mathrm{SLSA}} + 75\mathbf{1}_{\mathrm{RFC3161}} + 75\mathbf{1}_{\mathrm{OTS}} + \left\lfloor \frac{250\,F_{16}}{16} \right\rfloor + 125\mathbf{1}_{\mathrm{claims}} + 125\mathbf{1}_{\mathrm{limits}}`,
  },
  rcti_def: {
    label: "RCTI — Raw Catalog Throughput Index [0..1000]",
    tex: String.raw`\mathrm{RCTI}(e) = \min\!\left(400, \left\lfloor \frac{400\,P_{\mathrm{raw}}}{2027} \right\rfloor\right) + \min\!\left(350, \left\lfloor \frac{350\,Q_{\mathrm{OEIS}}}{586} \right\rfloor\right) + \min\!\left(250, \left\lfloor \frac{250\,P_{9\mathrm{d}}}{2027} \right\rfloor\right)`,
  },
  noise_share: {
    label: "LTS Non-Confirmed Leaderboard Point Share",
    tex: String.raw`\frac{954\,140 - 122\,251}{954\,140} = \frac{831\,889}{954\,140} \approx 87.19\%`,
  },
  banic_elezovic: {
    label: "Banic & Elezovic Conj. 7.7 Exact Closed Form",
    tex: String.raw`a_{\triangle} = \frac{1}{32} - \frac{4\sqrt{3}}{243}`,
  },
  shannon_c25: {
    label: "Odd-Cycle Zero-Error Shannon Capacity Lower Bound (0TH-2026-016)",
    tex: String.raw`\Theta(C_{25}) \ge 12.344196091426841 > 23125^{1/4} \approx 12.3316`,
  },
  ame_4_4_cnot: {
    label: "Global 7-CNOT Optimality & SL_4(Z) Perfect-Tensor Family (0TH-2026-034)",
    tex: String.raw`\min_{U \in \mathrm{GL}_4(\mathbb{F}_2)} \mathrm{CNOT}\!\left(\mathrm{AME}(4,4)\right) = 7,\quad M_{\mathbb{Z}} \in \mathrm{SL}_4(\mathbb{Z}) \implies \mathrm{AME}(4, n^2)\;\forall\, n \ge 1`,
  },
  mazzotta_erratum: {
    label: "Mazzotta (2020/2025) Published Erratum",
    tex: String.raw`\left|\mathrm{Pentagon}(3)\right| = 198 \neq 202 \quad (1\,115\text{ labeled solutions})`,
  },
} as const;

export type FormulaId = keyof typeof FORMULAS;

export interface KaTeXFormulaProps {
  readonly id: FormulaId;
  readonly displayMode?: boolean | undefined;
  readonly showLabel?: boolean | undefined;
  readonly caption?: string | undefined;
  readonly className?: string | undefined;
}

export function KaTeXFormula({
  id,
  displayMode = true,
  showLabel = true,
  caption,
  className = "",
}: KaTeXFormulaProps) {
  if (!Object.prototype.hasOwnProperty.call(FORMULAS, id)) {
    return null;
  }
  const entry = FORMULAS[id];
  const html = katex.renderToString(entry.tex, {
    displayMode,
    throwOnError: false,
    strict: "warn",
    trust: false,
    output: "htmlAndMathml",
  });

  if (!displayMode) {
    return (
      <span
        className={`r2s-katex inline-block align-middle ${className}`}
        dangerouslySetInnerHTML={{ __html: html }}
      />
    );
  }

  return (
    <figure
      className={`r2s-katex min-w-0 max-w-full overflow-hidden rounded-md border border-[#94a3b8]/20 bg-[#0b0b10] px-4 py-3 ${className}`}
    >
      {showLabel ? (
        <figcaption className="mb-2 font-mono text-[10px] font-semibold uppercase tracking-[0.14em] text-[#ff4d6d]">
          {caption ?? entry.label}
        </figcaption>
      ) : null}
      <div
        className="min-w-0 max-w-full overflow-x-auto py-1"
        dangerouslySetInnerHTML={{ __html: html }}
      />
    </figure>
  );
}
