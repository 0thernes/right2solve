// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import { useState } from "react";
import type { PaperRecord } from "@/lib/schemas";

export type CameraPreset = "fortress_vs_swarm" | "six_kernel_shells" | "signal_decay";

export interface LatticePaperNode {
  readonly id: string;
  readonly slug: string;
  readonly title: string;
  readonly lean_theorems: number | null;
  readonly kernels: number | null;
  readonly zero_mathlib: boolean;
  readonly zenodo_doi: string | null;
  readonly swhid: string | null;
  readonly repo_url: string | null;
}

export const SIX_KERNELS = [
  { name: "lean 4.35.0", radius: 1.05, color: "#ff1e38", svgRadius: 34 },
  { name: "leanchecker --fresh", radius: 1.32, color: "#ff4d6d", svgRadius: 50 },
  { name: "leanchecker -paranoid", radius: 1.58, color: "#dc143c", svgRadius: 66 },
  { name: "con-leche", radius: 1.84, color: "#fb7185", svgRadius: 82 },
  { name: "con-ron", radius: 2.1, color: "#f59e0b", svgRadius: 98 },
  { name: "nanoda_bin", radius: 2.36, color: "#f5f2f0", svgRadius: 114 },
] as const;

export const LTS_CLOUD_SEGMENTS = [
  { key: "pending", label: "Pending Backlog", share: 38.9, points: "371,102 pts", color: "#f59e0b" },
  { key: "known", label: "Already Known", share: 29.9, points: "284,812 pts", color: "#64748b" },
  { key: "confirmed", label: "Confirmed Open Core", share: 12.8, points: "122,251 pts", color: "#10b981" },
  { key: "misstated", label: "Misstated / Bogus", share: 9.8, points: "93,682 pts", color: "#ff1e38" },
  { key: "step", label: "Fragmented Steps", share: 8.6, points: "82,100 pts", color: "#475569" },
] as const;

export function buildDefaultLatticeNodes(papers?: readonly PaperRecord[]): LatticePaperNode[] {
  if (papers && papers.length > 0) {
    const tier1 = papers.filter((p) => p.tier === "tier1").slice(0, 40);
    if (tier1.length > 0) {
      return tier1.map((p) => ({
        id: p.id,
        slug: p.slug,
        title: p.title,
        lean_theorems: p.lean_theorems,
        kernels: p.kernels,
        zero_mathlib: p.zero_mathlib,
        zenodo_doi: p.zenodo_doi,
        swhid: p.swhid,
        repo_url: p.repo_url && p.repo_url.startsWith("https://") ? p.repo_url : null,
      }));
    }
  }

  // Zero fabricated DOIs, SWHIDs, or theorem counts when `papers` is omitted (Rule R6)
  return Array.from({ length: 40 }, (_, i) => {
    const num = String(i + 1).padStart(3, "0");
    return {
      id: `NODE-${num}`,
      slug: `tier1-slot-${num}`,
      title: `Tier-I verification node ${num} (pass explorer.json papers to inspect pinned metadata)`,
      lean_theorems: null,
      kernels: null,
      zero_mathlib: true,
      zenodo_doi: null,
      swhid: null,
      repo_url: null,
    };
  });
}

function createPrng(seed: number): () => number {
  let state = seed >>> 0;
  return () => {
    state = (state + 0x6d2b79f5) >>> 0;
    let t = Math.imul(state ^ (state >>> 15), 1 | state);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

interface SvgCloudParticle {
  readonly x: number;
  readonly y: number;
  readonly r: number;
  readonly color: string;
  readonly opacity: number;
  readonly key: string;
}

const SVG_CLOUD_PARTICLES: readonly SvgCloudParticle[] = (() => {
  const rand = createPrng(20261205);
  const particles: SvgCloudParticle[] = [];
  const total = 180;
  const cx = 360;
  const cy = 220;

  for (let i = 0; i < total; i += 1) {
    const frac = (i / total) * 100;
    let segment: (typeof LTS_CLOUD_SEGMENTS)[number] = LTS_CLOUD_SEGMENTS[0];
    let cumulative = 0;
    for (const seg of LTS_CLOUD_SEGMENTS) {
      cumulative += seg.share;
      if (frac <= cumulative) {
        segment = seg;
        break;
      }
    }

    const angle = rand() * Math.PI * 2;
    const isConfirmedCore = segment.key === "confirmed";
    const radiusX = isConfirmedCore ? 132 + rand() * 32 : 158 + rand() * 165;
    const radiusY = isConfirmedCore ? 92 + rand() * 24 : 112 + rand() * 94;
    const x = Math.round((cx + Math.cos(angle) * radiusX) * 10) / 10;
    const y = Math.round((cy + Math.sin(angle) * radiusY) * 10) / 10;

    particles.push({
      x,
      y,
      r: segment.key === "misstated" ? 2.8 : isConfirmedCore ? 2.4 : 1.9 + rand() * 1.1,
      color: segment.color,
      opacity: segment.key === "misstated" ? 0.9 : isConfirmedCore ? 0.85 : 0.62,
      key: segment.key,
    });
  }
  return particles;
})();

function hexPoints(cx: number, cy: number, r: number, rotationDeg = 0): string {
  const pts: string[] = [];
  for (let i = 0; i < 6; i += 1) {
    const rad = ((i * 60 + rotationDeg) * Math.PI) / 180;
    pts.push(`${(cx + Math.cos(rad) * r).toFixed(1)},${(cy + Math.sin(rad) * r).toFixed(1)}`);
  }
  return pts.join(" ");
}

export interface LatticeFallbackSvgProps {
  readonly nodes: readonly LatticePaperNode[];
  readonly selectedNodeId: string | null;
  readonly onSelectNode: (node: LatticePaperNode) => void;
  readonly preset: CameraPreset;
  readonly reducedMotion?: boolean | undefined;
}

export function LatticeFallbackSvg({
  nodes,
  selectedNodeId,
  onSelectNode,
  preset,
  reducedMotion = false,
}: LatticeFallbackSvgProps) {
  const [focusedNodeId, setFocusedNodeId] = useState<string | null>(null);
  const cx = 360;
  const cy = 220;

  const viewBox =
    preset === "six_kernel_shells"
      ? "180 75 360 290"
      : preset === "signal_decay"
        ? "60 30 600 380"
        : "0 0 720 440";

  return (
    <div className="relative h-full w-full overflow-hidden bg-[#050507]">
      <svg
        viewBox={viewBox}
        role="img"
        aria-label="Interactive 2D Verification Lattice: 0thernes 6-kernel 40-paper fortress vs lefttosolve.com point distribution"
        className="h-full w-full select-none"
      >
        <defs>
          <radialGradient id="r2sCoreGlow" cx="50%" cy="50%" r="50%">
            <stop offset="0%" stopColor="#ff1e38" stopOpacity="0.45" />
            <stop offset="55%" stopColor="#7f0019" stopOpacity="0.18" />
            <stop offset="100%" stopColor="#050507" stopOpacity="0" />
          </radialGradient>
          <radialGradient id="r2sEmeraldAura" cx="50%" cy="50%" r="50%">
            <stop offset="0%" stopColor="#10b981" stopOpacity="0.14" />
            <stop offset="100%" stopColor="#050507" stopOpacity="0" />
          </radialGradient>
        </defs>

        {/* Subtle telemetry coordinate grid */}
        <g stroke="#94a3b8" strokeOpacity="0.08" strokeWidth="1">
          <line x1="0" y1={cy} x2="720" y2={cy} strokeDasharray="4 6" />
          <line x1={cx} y1="0" x2={cx} y2="440" strokeDasharray="4 6" />
          <ellipse cx={cx} cy={cy} rx="250" ry="165" fill="none" strokeDasharray="2 6" />
          <ellipse cx={cx} cy={cy} rx="320" ry="205" fill="none" strokeDasharray="2 8" />
        </g>

        {/* Core crimson plasma aura */}
        <circle cx={cx} cy={cy} r="142" fill="url(#r2sCoreGlow)" />
        {preset === "signal_decay" ? (
          <circle cx={cx} cy={cy} r="180" fill="url(#r2sEmeraldAura)" />
        ) : null}

        {/* Outer LTS Debris Cloud (180 proportional particles) */}
        <g aria-hidden="true">
          {SVG_CLOUD_PARTICLES.map((p, idx) => {
            const emphasized =
              preset === "signal_decay"
                ? p.key === "misstated" || p.key === "pending" || p.key === "confirmed"
                : preset !== "six_kernel_shells";
            return (
              <circle
                key={`${p.key}-${idx}`}
                cx={p.x}
                cy={p.y}
                r={preset === "signal_decay" && p.key === "misstated" ? p.r * 1.25 : p.r}
                fill={p.color}
                fillOpacity={emphasized ? p.opacity : 0.22}
              />
            );
          })}
        </g>

        {/* 6 Concentric Verification Kernel Shells */}
        <g>
          {SIX_KERNELS.map((kernel, idx) => (
            <g key={kernel.name}>
              <polygon
                points={hexPoints(cx, cy, kernel.svgRadius, idx % 2 === 0 ? 0 : 30)}
                fill={idx === 0 ? "rgba(220,20,60,0.22)" : "rgba(18,18,26,0.12)"}
                stroke={kernel.color}
                strokeWidth={preset === "six_kernel_shells" ? 1.6 : 1.15}
                strokeOpacity={preset === "six_kernel_shells" ? 0.9 : 0.65}
              />
              {preset === "six_kernel_shells" ? (
                <text
                  x={cx + kernel.svgRadius + 4}
                  y={cy - 4 + (idx % 2 === 0 ? -6 : 10)}
                  fill="#f5f2f0"
                  fontSize="8.5"
                  fontFamily="ui-monospace, SFMono-Regular, monospace"
                >
                  K{idx + 1}: {kernel.name}
                </text>
              ) : null}
            </g>
          ))}
        </g>

        {/* Radiant Inner Anchor */}
        <circle cx={cx} cy={cy} r="10" fill="#ff1e38" fillOpacity="0.9" />
        <circle cx={cx} cy={cy} r="4.5" fill="#f5f2f0" />

        {/* 40 Clickable Tier-I Paper Nodes */}
        <g>
          {nodes.map((node, i) => {
            const ring = i < 16 ? 0 : 1;
            const ringCount = ring === 0 ? 16 : Math.max(1, nodes.length - 16);
            const ringIndex = ring === 0 ? i : i - 16;
            const r = ring === 0 ? 74 : 108;
            const angle = (ringIndex / ringCount) * Math.PI * 2 - Math.PI / 2;
            const x = cx + Math.cos(angle) * r;
            const y = cy + Math.sin(angle) * r;
            const isSelected = selectedNodeId === node.id;
            const isFocused = focusedNodeId === node.id;
            const theoremSuffix =
              node.lean_theorems !== null ? ` (${node.lean_theorems} theorems)` : "";

            return (
              <g
                key={node.id}
                role="button"
                tabIndex={0}
                aria-label={`Inspect ${node.id} ${node.slug}${theoremSuffix}`}
                onClick={() => onSelectNode(node)}
                onFocus={() => setFocusedNodeId(node.id)}
                onBlur={() => setFocusedNodeId((prev) => (prev === node.id ? null : prev))}
                onKeyDown={(ev) => {
                  if (ev.key === "Enter" || ev.key === " ") {
                    ev.preventDefault();
                    onSelectNode(node);
                  }
                }}
                className="r2s-svg-node cursor-pointer"
              >
                {isFocused ? (
                  <circle
                    cx={x}
                    cy={y}
                    r="11.5"
                    fill="none"
                    stroke="#f5f2f0"
                    strokeWidth="2"
                    strokeDasharray="3 2"
                  />
                ) : null}
                {isSelected ? (
                  <circle
                    cx={x}
                    cy={y}
                    r="10"
                    fill="none"
                    stroke="#ff1e38"
                    strokeWidth="1.75"
                  />
                ) : null}
                <circle
                  cx={x}
                  cy={y}
                  r={isSelected ? 5.2 : 3.8}
                  fill={node.zero_mathlib ? "#ff4d6d" : "#fbbf24"}
                  stroke="#f5f2f0"
                  strokeWidth={isSelected || isFocused ? 1.5 : 0.8}
                />
              </g>
            );
          })}
        </g>

        {/* HUD Labels */}
        <text
          x="18"
          y="24"
          fill="#ff4d6d"
          fontSize="10"
          fontWeight="700"
          letterSpacing="1.6"
          fontFamily="ui-monospace, SFMono-Regular, monospace"
        >
          2D VECTOR LATTICE · {reducedMotion ? "REDUCED MOTION SAFE" : "INTERACTIVE FALLBACK"}
        </text>
        <text
          x="18"
          y="424"
          fill="#94a3b8"
          fontSize="9.5"
          fontFamily="ui-monospace, SFMono-Regular, monospace"
        >
          CORE: 6 KERNELS · 40 TIER-I NODES (CLICK NODE) · OUTER CLOUD: 87.2% NON-CONFIRMED LTS PTS
        </text>
      </svg>
    </div>
  );
}
