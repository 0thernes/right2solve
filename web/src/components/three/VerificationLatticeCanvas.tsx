// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import { Box, ExternalLink, Eye, Layers, Sparkles, X } from "lucide-react";
import dynamic from "next/dynamic";
import {
  Component,
  type ReactNode,
  useEffect,
  useMemo,
  useRef,
  useState,
  useSyncExternalStore,
} from "react";
import {
  buildDefaultLatticeNodes,
  LatticeFallbackSvg,
  LTS_CLOUD_SEGMENTS,
  type CameraPreset,
  type LatticePaperNode,
} from "@/components/three/LatticeFallbackSvg";
import type { PaperRecord } from "@/lib/schemas";

const DynamicLatticeScene = dynamic(
  () => import("@/components/three/VerificationLatticeScene"),
  {
    ssr: false,
    loading: () => (
      <div className="flex h-full w-full items-center justify-center bg-[#050507] font-mono text-xs text-[#94a3b8]">
        Initializing 6-Kernel Verification Lattice...
      </div>
    ),
  },
);

let cachedWebGLSupport: boolean | null = null;

function detectWebGLSupport(): boolean {
  if (cachedWebGLSupport !== null) return cachedWebGLSupport;
  if (typeof window === "undefined" || typeof document === "undefined") {
    return false;
  }
  try {
    const canvas = document.createElement("canvas");
    const gl = canvas.getContext("webgl2") ?? canvas.getContext("webgl");
    if (!gl) {
      cachedWebGLSupport = false;
      return false;
    }
    const loseExt = gl.getExtension("WEBGL_lose_context");
    if (loseExt) {
      loseExt.loseContext();
    }
    cachedWebGLSupport = true;
    return true;
  } catch {
    cachedWebGLSupport = false;
    return false;
  }
}

function subscribeNoop(): () => void {
  return () => undefined;
}

function subscribeReducedMotion(listener: () => void): () => void {
  if (typeof window === "undefined" || typeof window.matchMedia !== "function") {
    return () => undefined;
  }
  const mq = window.matchMedia("(prefers-reduced-motion: reduce)");
  mq.addEventListener("change", listener);
  return () => mq.removeEventListener("change", listener);
}

function getReducedMotionSnapshot(): boolean {
  if (typeof window === "undefined" || typeof window.matchMedia !== "function") {
    return true;
  }
  return window.matchMedia("(prefers-reduced-motion: reduce)").matches;
}

interface CanvasErrorBoundaryProps {
  readonly fallback: ReactNode;
  readonly children: ReactNode;
}

interface CanvasErrorBoundaryState {
  readonly hasError: boolean;
}

class WebGLErrorBoundary extends Component<CanvasErrorBoundaryProps, CanvasErrorBoundaryState> {
  override state: CanvasErrorBoundaryState = { hasError: false };

  static getDerivedStateFromError(): CanvasErrorBoundaryState {
    return { hasError: true };
  }

  override componentDidCatch(): void {
    // Gracefully degraded to interactive 2D SVG lattice
  }

  override render() {
    if (this.state.hasError) {
      return this.props.fallback;
    }
    return this.props.children;
  }
}

const PRESET_BUTTONS: ReadonlyArray<{ readonly id: CameraPreset; readonly label: string }> = [
  { id: "fortress_vs_swarm", label: "FORTRESS VS SWARM" },
  { id: "six_kernel_shells", label: "6-KERNEL SHELLS" },
  { id: "signal_decay", label: "SIGNAL DECAY" },
];

export interface VerificationLatticeCanvasProps {
  readonly papers?: readonly PaperRecord[] | undefined;
  readonly heightClass?: string | undefined;
  readonly className?: string | undefined;
}

export function VerificationLatticeCanvas({
  papers,
  heightClass = "h-[400px] sm:h-[480px]",
  className = "",
}: VerificationLatticeCanvasProps) {
  const containerRef = useRef<HTMLDivElement>(null);
  const [preset, setPreset] = useState<CameraPreset>("fortress_vs_swarm");
  const [renderModeOverride, setRenderModeOverride] = useState<"2d" | "3d" | null>(null);
  const [contextLost, setContextLost] = useState(false);
  const [isVisible, setIsVisible] = useState(true);
  const [selectedNode, setSelectedNode] = useState<LatticePaperNode | null>(null);

  const webglSupported = useSyncExternalStore(
    subscribeNoop,
    detectWebGLSupport,
    () => false,
  );
  const reducedMotion = useSyncExternalStore(
    subscribeReducedMotion,
    getReducedMotionSnapshot,
    () => true,
  );

  const nodes = useMemo(() => buildDefaultLatticeNodes(papers), [papers]);

  useEffect(() => {
    const el = containerRef.current;
    if (!el || typeof IntersectionObserver === "undefined") return;
    const observer = new IntersectionObserver(
      (entries) => {
        const first = entries[0];
        if (first) {
          setIsVisible(first.isIntersecting);
        }
      },
      { threshold: 0.08 },
    );
    observer.observe(el);
    return () => observer.disconnect();
  }, []);

  const canUse3d = webglSupported && !contextLost;

  const effectiveMode: "2d" | "3d" = (() => {
    if (!canUse3d) return "2d";
    if (renderModeOverride !== null) return renderModeOverride;
    return reducedMotion ? "2d" : "3d";
  })();

  const fallbackSvg = (
    <LatticeFallbackSvg
      nodes={nodes}
      selectedNodeId={selectedNode?.id ?? null}
      onSelectNode={setSelectedNode}
      preset={preset}
      reducedMotion={reducedMotion}
    />
  );

  return (
    <div
      ref={containerRef}
      className={`hud-panel-crimson hud-reticle overflow-hidden rounded-lg ${className}`}
    >
      {/* Top Control Bar */}
      <div className="flex flex-wrap items-center justify-between gap-2 border-b border-[#ff4d6d]/25 bg-[#0b0b10]/95 px-3.5 py-2.5">
        <div className="flex flex-wrap items-center gap-1.5" role="group" aria-label="Lattice camera presets">
          {PRESET_BUTTONS.map((btn) => {
            const active = preset === btn.id;
            return (
              <button
                key={btn.id}
                type="button"
                onClick={() => setPreset(btn.id)}
                aria-pressed={active}
                className={`rounded px-2.5 py-1 font-mono text-[11px] font-semibold tracking-wider transition-colors ${
                  active
                    ? "bg-[#dc143c] text-[#f5f2f0] shadow-[0_0_12px_rgba(255,30,56,0.45)]"
                    : "border border-[#94a3b8]/25 bg-[#12121a] text-[#94a3b8] hover:border-[#ff4d6d]/50 hover:text-[#f5f2f0]"
                }`}
              >
                {btn.label}
              </button>
            );
          })}
        </div>

        <div className="flex items-center gap-2">
          <span className="hidden items-center gap-1 font-mono text-[10px] text-[#94a3b8] sm:inline-flex">
            <Layers className="h-3 w-3 text-[#ff4d6d]" aria-hidden="true" />
            <span>{effectiveMode === "3d" ? "WebGL 3D" : "2D SVG"}</span>
          </span>
          <button
            type="button"
            onClick={() =>
              setRenderModeOverride(effectiveMode === "3d" ? "2d" : "3d")
            }
            disabled={!canUse3d}
            aria-label={
              canUse3d
                ? `Switch verification lattice to ${effectiveMode === "3d" ? "2D SVG" : "3D WebGL"} mode`
                : "WebGL unavailable; displaying 2D SVG lattice"
            }
            className="inline-flex items-center gap-1.5 rounded border border-[#ff4d6d]/45 bg-[#12121a] px-2.5 py-1 font-mono text-[11px] font-semibold text-[#f5f2f0] transition-colors hover:bg-[#7f0019]/50 disabled:cursor-not-allowed disabled:opacity-50"
          >
            {effectiveMode === "3d" ? (
              <>
                <Eye className="h-3.5 w-3.5 text-[#ff4d6d]" aria-hidden="true" />
                <span>2D SVG</span>
              </>
            ) : (
              <>
                <Box className="h-3.5 w-3.5 text-[#ff4d6d]" aria-hidden="true" />
                <span>{canUse3d ? "3D WebGL" : "2D ONLY"}</span>
              </>
            )}
          </button>
        </div>
      </div>

      {/* Viewport */}
      <div className={`relative w-full ${heightClass}`}>
        {effectiveMode === "3d" ? (
          <WebGLErrorBoundary fallback={fallbackSvg}>
            <DynamicLatticeScene
              nodes={nodes}
              selectedNodeId={selectedNode?.id ?? null}
              onSelectNode={setSelectedNode}
              preset={preset}
              paused={!isVisible}
              onContextLost={() => setContextLost(true)}
            />
          </WebGLErrorBoundary>
        ) : (
          fallbackSvg
        )}

        {/* Selected Node Inspector Overlay */}
        {selectedNode ? (() => {
          const safeDoiHref =
            selectedNode.zenodo_doi && /^10\.\d{4,9}\/[^\s<>"]+$/.test(selectedNode.zenodo_doi)
              ? `https://doi.org/${selectedNode.zenodo_doi}`
              : null;
          const safeRepoHref =
            selectedNode.repo_url && selectedNode.repo_url.startsWith("https://")
              ? selectedNode.repo_url
              : null;

          return (
            <div
              role="dialog"
              aria-label={`Tier-I paper details for ${selectedNode.id}`}
              className="absolute right-3 bottom-3 left-3 z-20 max-w-md rounded-md border border-[#ff4d6d]/55 bg-[#0b0b10]/95 p-3.5 shadow-[0_8px_32px_rgba(0,0,0,0.85)] backdrop-blur-md sm:left-auto"
            >
              <div className="flex items-start justify-between gap-2">
                <div className="flex items-center gap-2 font-mono text-[11px]">
                  <Sparkles className="h-3.5 w-3.5 text-[#ff4d6d]" aria-hidden="true" />
                  <span className="font-bold text-[#ff4d6d]">{selectedNode.id}</span>
                  {selectedNode.kernels !== null ? (
                    <span className="rounded bg-[#12121a] px-1.5 py-0.5 text-[10px] text-[#34d399]">
                      {selectedNode.zero_mathlib ? "0-Mathlib" : "Mathlib"} · {selectedNode.kernels}K
                    </span>
                  ) : null}
                </div>
                <button
                  type="button"
                  onClick={() => setSelectedNode(null)}
                  aria-label="Close paper node inspector"
                  className="rounded p-0.5 text-[#94a3b8] hover:text-[#f5f2f0]"
                >
                  <X className="h-4 w-4" aria-hidden="true" />
                </button>
              </div>
              <p className="mt-1.5 line-clamp-2 text-xs font-medium leading-snug text-[#f5f2f0]">
                {selectedNode.title}
              </p>
              <div className="mt-2 flex flex-wrap items-center gap-x-3 gap-y-1 font-mono text-[10px] text-[#94a3b8]">
                {selectedNode.lean_theorems !== null ? (
                  <span className="font-mono-tabular text-[#f5f2f0]">
                    {selectedNode.lean_theorems.toLocaleString("en-US")} Lean theorems
                  </span>
                ) : null}
                {safeDoiHref && selectedNode.zenodo_doi ? (
                  <a
                    href={safeDoiHref}
                    target="_blank"
                    rel="noopener noreferrer"
                    className="inline-flex items-center gap-0.5 text-[#ff4d6d] hover:underline"
                  >
                    <span>DOI: {selectedNode.zenodo_doi}</span>
                    <ExternalLink className="h-2.5 w-2.5" aria-hidden="true" />
                  </a>
                ) : selectedNode.swhid ? (
                  <span>DOI: Archive pin</span>
                ) : (
                  <span>Metadata unloaded</span>
                )}
                {safeRepoHref ? (
                  <a
                    href={safeRepoHref}
                    target="_blank"
                    rel="noopener noreferrer"
                    className="inline-flex items-center gap-0.5 text-[#f5f2f0] hover:text-[#ff4d6d]"
                  >
                    <span>Repo</span>
                    <ExternalLink className="h-2.5 w-2.5" aria-hidden="true" />
                  </a>
                ) : null}
              </div>
            </div>
          );
        })() : (
          <div className="pointer-events-none absolute right-3 bottom-3 rounded border border-[#94a3b8]/25 bg-[#0b0b10]/85 px-2.5 py-1 font-mono text-[10px] text-[#94a3b8]">
            Click any of the 40 Tier-I nodes to inspect DOI &amp; repo
          </div>
        )}
      </div>

      {/* Bottom Legend Bar */}
      <div className="flex flex-wrap items-center justify-between gap-2 border-t border-[#94a3b8]/15 bg-[#0b0b10]/95 px-3.5 py-2 font-mono text-[10px]">
        <div className="flex flex-wrap items-center gap-x-3.5 gap-y-1">
          <span className="inline-flex items-center gap-1.5 text-[#f5f2f0]">
            <span className="h-2 w-2 rounded-sm bg-[#ff1e38]" aria-hidden="true" />
            <span>0thernes 6-Kernel Fortress (40 Tier-I Nodes)</span>
          </span>
          {LTS_CLOUD_SEGMENTS.map((seg) => (
            <span key={seg.key} className="inline-flex items-center gap-1 text-[#94a3b8]">
              <span
                className="h-2 w-2 rounded-full"
                style={{ backgroundColor: seg.color }}
                aria-hidden="true"
              />
              <span>
                {seg.share}% {seg.label}
              </span>
            </span>
          ))}
        </div>
      </div>
    </div>
  );
}
