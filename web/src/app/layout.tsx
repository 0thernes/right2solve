// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Minimal Task 4 root layout shell (replaced with full Cyber-Crimson HUD in Task 5/6).

import type { Metadata } from "next";
import type { ReactNode } from "react";

export const metadata: Metadata = {
  metadataBase: new URL(process.env.SITE_URL ?? "https://right2solve.com"),
  title: "right2solve — Formal Verification Benchmark & Passive Web/SRE Forensic Audit",
  description:
    "Entity-blind Lean 4.35.0 formal verification benchmark, 52 single-class Rule R7 forensic findings, and Grade A+ counter-architecture auditing lefttosolve.com.",
};

export default function RootLayout({ children }: { children: ReactNode }) {
  return (
    <html lang="en">
      <body>{children}</body>
    </html>
  );
}
