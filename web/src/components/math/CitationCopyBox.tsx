// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import { BookOpen, Check, Copy } from "lucide-react";
import { useState } from "react";

const BIBTEX_CITATION = `@misc{donahue2026right2solve,
  author       = {Donahue, Alexander Stephen},
  title        = {right2solve: Entity-Blind Formal Benchmarking, Multi-Kernel Verification, and Passive Web/SRE Forensics of Automated Proof Mills},
  year         = {2026},
  month        = dec,
  publisher    = {0thernes (Independent Research Archive)},
  note         = {Independent scientific and forensic audit -- not peer reviewed. ORCID: 0009-0006-8168-9648},
  howpublished = {\\url{https://right2solve.com}},
  url          = {https://github.com/0thernes/right2solve}
}`;

const CFF_CITATION = `cff-version: 1.2.0
message: "If you cite this platform, formalization, or white paper, please use these metadata. Code is Apache-2.0; manuscripts, datasets, and documentation are CC-BY-4.0."
title: "right2solve: Entity-Blind Formal Benchmarking, Multi-Kernel Verification & Passive Web/SRE Forensics of Automated Proof Mills"
type: software
authors:
  - family-names: "Donahue"
    given-names: "Alexander Stephen"
    orcid: "https://orcid.org/0009-0006-8168-9648"
    alias: "0thernes"
    affiliation: "Independent Researcher, Spokane, WA, USA"
    email: "0_0@0thernes.art"
version: "1.0.0"
date-released: "2026-12-05"
repository-code: "https://github.com/0thernes/right2solve"
url: "https://right2solve.com"
license:
  - Apache-2.0
  - CC-BY-4.0`;

const PLAIN_CITATION = `Donahue, A. S. (2026, December 5). right2solve: Entity-Blind Formal Benchmarking, Multi-Kernel Verification & Passive Web/SRE Forensics of Automated Proof Mills (Version 1.0.0) [Independent scientific & forensic audit — not peer reviewed]. ORCID: 0009-0006-8168-9648. https://right2solve.com · https://github.com/0thernes/right2solve`;

type CitationFormat = "bibtex" | "cff" | "plain";

export interface CitationCopyBoxProps {
  readonly defaultFormat?: CitationFormat | undefined;
  readonly className?: string | undefined;
}

export function CitationCopyBox({
  defaultFormat = "bibtex",
  className = "",
}: CitationCopyBoxProps) {
  const [format, setFormat] = useState<CitationFormat>(defaultFormat);
  const [copied, setCopied] = useState(false);

  const text =
    format === "bibtex"
      ? BIBTEX_CITATION
      : format === "cff"
        ? CFF_CITATION
        : PLAIN_CITATION;

  const handleCopy = async () => {
    try {
      await navigator.clipboard.writeText(text);
      setCopied(true);
      window.setTimeout(() => setCopied(false), 2000);
    } catch {
      setCopied(false);
    }
  };

  return (
    <div className={`hud-panel overflow-hidden rounded-lg ${className}`}>
      <div className="flex flex-wrap items-center justify-between gap-2 border-b border-[#94a3b8]/15 bg-[#0b0b10] px-4 py-2.5">
        <div className="flex items-center gap-2">
          <BookOpen className="h-4 w-4 text-[#ff4d6d]" aria-hidden="true" />
          <span className="font-mono text-xs font-semibold text-[#f5f2f0]">
            Cite right2solve (ORCID 0009-0006-8168-9648)
          </span>
        </div>

        <div className="flex items-center gap-2">
          <div role="tablist" aria-label="Citation format" className="flex items-center gap-1">
            {(
              [
                { id: "bibtex", label: "BibTeX" },
                { id: "cff", label: "CITATION.cff" },
                { id: "plain", label: "Plain" },
              ] as const
            ).map((tab) => (
              <button
                key={tab.id}
                type="button"
                role="tab"
                aria-selected={format === tab.id}
                onClick={() => {
                  setFormat(tab.id);
                  setCopied(false);
                }}
                className={`rounded px-2.5 py-1 font-mono text-[11px] font-semibold transition-colors ${
                  format === tab.id
                    ? "bg-[#dc143c] text-[#ffffff]"
                    : "border border-[#94a3b8]/25 bg-[#12121a] text-[#94a3b8] hover:text-[#f5f2f0]"
                }`}
              >
                {tab.label}
              </button>
            ))}
          </div>

          <button
            type="button"
            onClick={() => void handleCopy()}
            className="inline-flex items-center gap-1 rounded border border-[#ff4d6d]/45 bg-[#12121a] px-2.5 py-1 font-mono text-[11px] font-semibold text-[#f5f2f0] hover:bg-[#7f0019]/50"
          >
            {copied ? (
              <>
                <Check className="h-3 w-3 text-[#34d399]" aria-hidden="true" />
                <span>Copied</span>
              </>
            ) : (
              <>
                <Copy className="h-3 w-3" aria-hidden="true" />
                <span>Copy</span>
              </>
            )}
          </button>
        </div>
      </div>

      <pre className="overflow-x-auto bg-[#050507] p-4 font-mono text-xs leading-relaxed text-[#cbd5e1]">
        <code>{text}</code>
      </pre>
    </div>
  );
}
