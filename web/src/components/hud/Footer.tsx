// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import { ExternalLink, Shield, Terminal } from "lucide-react";
import Link from "next/link";
import { useVoice } from "@/components/hud/VoiceContext";

export function Footer() {
  const { copy } = useVoice();

  return (
    <footer className="mt-16 border-t border-[#ff4d6d]/25 bg-[#0b0b10]">
      <div className="mx-auto max-w-7xl px-4 py-10 sm:px-6">
        {/* Mandatory Epistemic Notice Bar */}
        <div className="mb-8 flex flex-col justify-between gap-3 rounded-md border border-[#ff4d6d]/30 bg-[#12121a] px-4 py-3 sm:flex-row sm:items-center">
          <div className="flex items-center gap-2.5">
            <Shield className="h-4 w-4 shrink-0 text-[#ff4d6d]" aria-hidden="true" />
            <p className="font-mono text-xs font-semibold text-[#f5f2f0]">
              {copy.honestBoundaries.peerReviewNotice}
            </p>
          </div>
          <p className="font-mono text-xs text-[#94a3b8]">
            Grand Millennium / Mega-Atlas Problems Retired:{" "}
            <span className="font-mono-tabular font-semibold text-[#f5f2f0]">
              {copy.honestBoundaries.grandProblemsRetired}
            </span>
          </p>
        </div>

        <div className="grid gap-8 md:grid-cols-3">
          {/* Author & Provenance */}
          <div className="space-y-2.5">
            <p className="font-display text-sm font-bold tracking-[0.14em] text-[#f5f2f0]">
              RIGHT2SOLVE · 0THERNES
            </p>
            <p className="text-xs leading-relaxed text-[#94a3b8]">
              Authored and operated solo by{" "}
              <span className="font-medium text-[#f5f2f0]">Alexander Stephen Donahue</span>{" "}
              (Independent Researcher, Spokane, WA, USA).{" "}
              <code className="text-[#ff4d6d]">0thernes</code> is an independent research lab and
              GitHub handle.
            </p>
            <div className="flex flex-wrap items-center gap-x-3 gap-y-1 font-mono text-xs text-[#94a3b8]">
              <a
                href="https://orcid.org/0009-0006-8168-9648"
                target="_blank"
                rel="noopener noreferrer"
                className="inline-flex items-center gap-1 text-[#f5f2f0] hover:text-[#ff4d6d]"
              >
                <span>ORCID 0009-0006-8168-9648</span>
                <ExternalLink className="h-3 w-3" aria-hidden="true" />
              </a>
              <a
                href="https://github.com/0thernes/right2solve"
                target="_blank"
                rel="noopener noreferrer"
                className="inline-flex items-center gap-1 text-[#f5f2f0] hover:text-[#ff4d6d]"
              >
                <span>github.com/0thernes/right2solve</span>
                <ExternalLink className="h-3 w-3" aria-hidden="true" />
              </a>
            </div>
            <p className="font-mono text-[11px] text-[#94a3b8]">
              Contact:{" "}
              <a href="mailto:0_0@0thernes.art" className="text-[#f5f2f0] hover:text-[#ff4d6d]">
                0_0@0thernes.art
              </a>
            </p>
          </div>

          {/* Platform Navigation */}
          <div className="space-y-2.5">
            <p className="font-mono text-xs font-semibold uppercase tracking-[0.14em] text-[#ff4d6d]">
              Verification Surfaces
            </p>
            <ul className="grid grid-cols-2 gap-1.5 font-mono text-xs text-[#94a3b8]">
              <li>
                <Link href="/" className="hover:text-[#f5f2f0]">
                  / Overview
                </Link>
              </li>
              <li>
                <Link href="/scorecard" className="hover:text-[#f5f2f0]">
                  /scorecard ORMEC
                </Link>
              </li>
              <li>
                <Link href="/audit" className="hover:text-[#f5f2f0]">
                  /audit Rule R7 (52)
                </Link>
              </li>
              <li>
                <Link href="/explorer" className="hover:text-[#f5f2f0]">
                  /explorer Corpus
                </Link>
              </li>
              <li>
                <Link href="/forensics" className="hover:text-[#f5f2f0]">
                  /forensics Web/SRE
                </Link>
              </li>
              <li>
                <Link href="/paper" className="hover:text-[#f5f2f0]">
                  /paper Monograph
                </Link>
              </li>
              <li>
                <Link href="/verify" className="hover:text-[#f5f2f0]">
                  /verify Lean 4.35.0
                </Link>
              </li>
            </ul>
          </div>

          {/* Machine Discovery & Licenses */}
          <div className="space-y-2.5">
            <p className="font-mono text-xs font-semibold uppercase tracking-[0.14em] text-[#ff4d6d]">
              Machine Discovery &amp; Integrity
            </p>
            <div className="flex flex-wrap gap-2 font-mono text-xs">
              <a
                href="/.well-known/security.txt"
                className="rounded border border-[#94a3b8]/25 bg-[#12121a] px-2.5 py-1 text-[#f5f2f0] hover:border-[#ff4d6d]/60"
              >
                security.txt
              </a>
              <a
                href="/llms.txt"
                className="rounded border border-[#94a3b8]/25 bg-[#12121a] px-2.5 py-1 text-[#f5f2f0] hover:border-[#ff4d6d]/60"
              >
                llms.txt
              </a>
              <a
                href="/llms-full.txt"
                className="rounded border border-[#94a3b8]/25 bg-[#12121a] px-2.5 py-1 text-[#f5f2f0] hover:border-[#ff4d6d]/60"
              >
                llms-full.txt
              </a>
              <a
                href="/openapi.json"
                className="rounded border border-[#94a3b8]/25 bg-[#12121a] px-2.5 py-1 text-[#f5f2f0] hover:border-[#ff4d6d]/60"
              >
                openapi.json
              </a>
              <a
                href="/api/health"
                className="rounded border border-[#94a3b8]/25 bg-[#12121a] px-2.5 py-1 text-[#34d399] hover:border-[#34d399]/60"
              >
                /api/health
              </a>
            </div>
            <p className="flex items-start gap-1.5 pt-1 text-[11px] leading-relaxed text-[#94a3b8]">
              <Terminal className="mt-0.5 h-3.5 w-3.5 shrink-0 text-[#94a3b8]" aria-hidden="true" />
              <span>
                Dual License: <strong className="text-[#f5f2f0]">Apache-2.0</strong> (code) ·{" "}
                <strong className="text-[#f5f2f0]">CC-BY-4.0</strong> (manuscripts, PDFs, datasets,
                docs). Zero user accounts, zero databases, zero cookies, zero third-party analytics.
              </span>
            </p>
          </div>
        </div>

        <div className="mt-8 border-t border-[#94a3b8]/15 pt-5 text-center font-mono text-[11px] text-[#94a3b8] sm:flex sm:items-center sm:justify-between sm:text-left">
          <p>© 2026 Alexander Stephen Donahue · Passive public HTTP GET/HEAD ethics only</p>
          <p className="mt-1 sm:mt-0">Baseline pinned: 2026-12-05T05:35:27Z · Archive commit faf49d4</p>
        </div>
      </div>
    </footer>
  );
}
