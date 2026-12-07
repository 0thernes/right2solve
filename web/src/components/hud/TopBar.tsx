// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import { FileText, Flame, Menu, Scale, ShieldCheck, X } from "lucide-react";
import Link from "next/link";
import { usePathname } from "next/navigation";
import { useState } from "react";
import { useVoice } from "@/components/hud/VoiceContext";

export interface NavRouteItem {
  readonly href: string;
  readonly label: string;
  readonly shortLabel: string;
}

export const NAV_ROUTES: readonly NavRouteItem[] = [
  { href: "/", label: "Overview", shortLabel: "Deck" },
  { href: "/scorecard", label: "Scorecard", shortLabel: "ORMEC" },
  { href: "/audit", label: "War Room", shortLabel: "R7 (52)" },
  { href: "/errata", label: "Errata", shortLabel: "31 Live" },
  { href: "/explorer", label: "Corpus", shortLabel: "Corpus" },
  { href: "/forensics", label: "Forensics", shortLabel: "Web/SRE" },
  { href: "/paper", label: "Paper", shortLabel: "PDF" },
  { href: "/verify", label: "Verify", shortLabel: "Lean" },
] as const;

export function TopBar() {
  const pathname = usePathname();
  const { mode, setMode } = useVoice();
  const [mobileOpen, setMobileOpen] = useState(false);

  const isActive = (href: string) =>
    href === "/" ? pathname === "/" : pathname === href || pathname.startsWith(`${href}/`);

  return (
    <header className="sticky top-0 z-50 border-b border-[#ff4d6d]/25 bg-[#050507]/92 backdrop-blur-md">
      <div className="mx-auto flex h-16 max-w-7xl items-center justify-between gap-2 px-3 sm:gap-3 sm:px-6">
        {/* Brand Emblem */}
        <Link
          href="/"
          className="group flex shrink-0 items-center gap-2 text-[#f5f2f0] no-underline sm:gap-2.5"
          onClick={() => setMobileOpen(false)}
        >
          <span
            aria-hidden="true"
            className="flex h-7 w-7 items-center justify-center rounded border border-[#ff4d6d]/60 bg-[#7f0019]/35 shadow-[0_0_16px_rgba(255,30,56,0.35)] transition-colors group-hover:border-[#ff1e38] group-hover:bg-[#dc143c]/40 sm:h-8 sm:w-8"
          >
            <svg viewBox="0 0 24 24" className="h-4 w-4 sm:h-4.5 sm:w-4.5" fill="none">
              <polygon
                points="12,2 21,7 21,17 12,22 3,17 3,7"
                stroke="#ff4d6d"
                strokeWidth="1.75"
              />
              <polygon
                points="12,6 17,9 17,15 12,18 7,15 7,9"
                stroke="#f5f2f0"
                strokeWidth="1.2"
                fill="rgba(220,20,60,0.3)"
              />
              <circle cx="12" cy="12" r="2" fill="#ff1e38" />
            </svg>
          </span>
          <div className="flex flex-col leading-none">
            <span className="font-display text-xs font-bold tracking-[0.1em] text-[#f5f2f0] sm:text-base sm:tracking-[0.14em]">
              RIGHT2SOLVE
            </span>
            <span className="mt-0.5 hidden font-mono text-[10px] tracking-[0.16em] text-[#ff4d6d] sm:block">
              0THERNES · 6-KERNEL
            </span>
          </div>
        </Link>

        {/* Desktop Primary Navigation (All 7 Routes) */}
        <nav aria-label="Primary navigation" className="hidden items-center gap-1 lg:flex">
          {NAV_ROUTES.map((item) => {
            const active = isActive(item.href);
            return (
              <Link
                key={item.href}
                href={item.href}
                aria-current={active ? "page" : undefined}
                className={`rounded px-2.5 py-1.5 font-mono text-xs font-medium tracking-wide transition-colors ${
                  active
                    ? "border border-[#ff4d6d]/55 bg-[#7f0019]/40 text-[#f5f2f0] shadow-[0_0_14px_rgba(220,20,60,0.3)]"
                    : "border border-transparent text-[#94a3b8] hover:border-[#94a3b8]/25 hover:bg-[#12121a] hover:text-[#f5f2f0]"
                }`}
              >
                {item.label}
              </Link>
            );
          })}
        </nav>

        {/* Controls: Dual-Voice Switcher + PDF CTA + Mobile Menu Button */}
        <div className="flex shrink-0 items-center gap-1.5 sm:gap-2">
          <div
            role="group"
            aria-label="Epistemic voice register"
            className="flex items-center rounded border border-[#94a3b8]/25 bg-[#0b0b10] p-0.5"
          >
            <button
              type="button"
              onClick={() => setMode("arena")}
              aria-pressed={mode === "arena"}
              className={`flex items-center gap-1 rounded-sm px-1.5 py-1 font-mono text-[10px] font-semibold tracking-wide transition-colors sm:px-2 sm:text-[11px] sm:tracking-wider ${
                mode === "arena"
                  ? "bg-[#dc143c] text-[#ffffff] shadow-[0_0_12px_rgba(255,30,56,0.45)]"
                  : "text-[#94a3b8] hover:text-[#f5f2f0]"
              }`}
            >
              <Flame className="hidden h-3 w-3 sm:inline" aria-hidden="true" />
              <span>ARENA</span>
            </button>
            <button
              type="button"
              onClick={() => setMode("referee")}
              aria-pressed={mode === "referee"}
              className={`flex items-center gap-1 rounded-sm px-1.5 py-1 font-mono text-[10px] font-semibold tracking-wide transition-colors sm:px-2 sm:text-[11px] sm:tracking-wider ${
                mode === "referee"
                  ? "bg-[#1e293b] text-[#f5f2f0] ring-1 ring-[#94a3b8]/45"
                  : "text-[#94a3b8] hover:text-[#f5f2f0]"
              }`}
            >
              <Scale className="hidden h-3 w-3 sm:inline" aria-hidden="true" />
              <span>REFEREE</span>
            </button>
          </div>

          <Link
            href="/paper"
            className="hidden items-center gap-1.5 rounded border border-[#ff4d6d]/55 bg-[#7f0019]/35 px-3 py-1.5 font-mono text-xs font-semibold tracking-wide text-[#ffffff] transition-colors hover:bg-[#dc143c] sm:inline-flex"
          >
            <FileText className="h-3.5 w-3.5" aria-hidden="true" />
            <span>PDF</span>
          </Link>

          <button
            type="button"
            onClick={() => setMobileOpen((prev) => !prev)}
            aria-expanded={mobileOpen}
            aria-controls="mobile-nav-drawer"
            aria-label={mobileOpen ? "Close navigation menu" : "Open navigation menu"}
            className="inline-flex h-8 w-8 items-center justify-center rounded border border-[#94a3b8]/30 bg-[#0b0b10] text-[#f5f2f0] hover:border-[#ff4d6d]/60 sm:h-9 sm:w-9 lg:hidden"
          >
            {mobileOpen ? (
              <X className="h-4.5 w-4.5" aria-hidden="true" />
            ) : (
              <Menu className="h-4.5 w-4.5" aria-hidden="true" />
            )}
          </button>
        </div>
      </div>

      {/* Mobile Navigation Drawer */}
      {mobileOpen ? (
        <nav
          id="mobile-nav-drawer"
          aria-label="Mobile navigation"
          className="border-t border-[#ff4d6d]/20 bg-[#0b0b10] px-4 py-3 lg:hidden"
        >
          <div className="grid grid-cols-2 gap-2">
            {NAV_ROUTES.map((item) => {
              const active = isActive(item.href);
              return (
                <Link
                  key={item.href}
                  href={item.href}
                  aria-current={active ? "page" : undefined}
                  onClick={() => setMobileOpen(false)}
                  className={`flex items-center justify-between rounded border px-3 py-2 font-mono text-xs font-medium ${
                    active
                      ? "border-[#ff4d6d]/60 bg-[#7f0019]/40 text-[#f5f2f0]"
                      : "border-[#94a3b8]/20 bg-[#12121a] text-[#94a3b8] hover:text-[#f5f2f0]"
                  }`}
                >
                  <span>{item.label}</span>
                  <span className="text-[10px] text-[#ff4d6d]">{item.shortLabel}</span>
                </Link>
              );
            })}
          </div>
          <div className="mt-3 flex items-center justify-between border-t border-[#94a3b8]/15 pt-2.5 text-[11px] text-[#94a3b8]">
            <span className="inline-flex items-center gap-1.5 font-mono">
              <ShieldCheck className="h-3.5 w-3.5 text-[#10b981]" aria-hidden="true" />
              Zero cookies · Zero trackers
            </span>
            <Link
              href="/paper"
              onClick={() => setMobileOpen(false)}
              className="font-mono font-semibold text-[#ff4d6d] hover:underline"
            >
              Read Paper →
            </Link>
          </div>
        </nav>
      ) : null}
    </header>
  );
}
