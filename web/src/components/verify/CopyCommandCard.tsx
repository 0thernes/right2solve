// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import { Check, Copy, Terminal } from "lucide-react";
import { useState } from "react";

export interface ReplicationStep {
  readonly id: string;
  readonly label: string;
  readonly description: string;
  readonly command: string;
}

export interface CopyCommandCardProps {
  readonly steps: readonly ReplicationStep[];
}

export function CopyCommandCard({ steps }: CopyCommandCardProps) {
  const [copiedId, setCopiedId] = useState<string | null>(null);

  const handleCopy = async (id: string, command: string) => {
    try {
      await navigator.clipboard.writeText(command);
      setCopiedId(id);
      window.setTimeout(() => setCopiedId((prev) => (prev === id ? null : prev)), 2000);
    } catch {
      setCopiedId(null);
    }
  };

  return (
    <div className="space-y-3">
      {steps.map((step, index) => {
        const isCopied = copiedId === step.id;
        return (
          <div
            key={step.id}
            className="overflow-hidden rounded-lg border border-[#94a3b8]/20 bg-[#0b0b10]"
          >
            <div className="flex flex-wrap items-center justify-between gap-2 border-b border-[#94a3b8]/15 bg-[#12121a] px-4 py-2.5">
              <div className="flex items-center gap-2">
                <span className="font-mono-tabular flex h-5 w-5 items-center justify-center rounded border border-[#ff4d6d]/50 bg-[#7f0019]/35 font-mono text-[10px] font-bold text-[#ff4d6d]">
                  {index + 1}
                </span>
                <div>
                  <p className="font-mono text-xs font-semibold text-[#f5f2f0]">
                    {step.label}
                  </p>
                  <p className="text-[11px] text-[#94a3b8]">{step.description}</p>
                </div>
              </div>

              <button
                type="button"
                onClick={() => void handleCopy(step.id, step.command)}
                className="inline-flex items-center gap-1 rounded border border-[#94a3b8]/30 bg-[#0b0b10] px-2.5 py-1 font-mono text-[11px] font-medium text-[#f5f2f0] transition-colors hover:border-[#ff4d6d]/60"
              >
                {isCopied ? (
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

            <pre className="overflow-x-auto bg-[#050507] px-4 py-3 font-mono text-xs leading-relaxed text-[#cbd5e1]">
              <code className="flex items-start gap-2">
                <Terminal className="mt-1 h-3.5 w-3.5 shrink-0 text-[#ff4d6d]" aria-hidden="true" />
                <span>{step.command}</span>
              </code>
            </pre>
          </div>
        );
      })}
    </div>
  );
}
