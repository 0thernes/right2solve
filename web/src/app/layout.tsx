// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import "katex/dist/katex.min.css";
import type { Metadata } from "next";
import localFont from "next/font/local";
import type { ReactNode } from "react";
import { Footer } from "@/components/hud/Footer";
import { LiveDeltaTicker } from "@/components/hud/LiveDeltaTicker";
import { TopBar } from "@/components/hud/TopBar";
import { VoiceProvider } from "@/components/hud/VoiceContext";
import "./globals.css";

const spaceGrotesk = localFont({
  src: "./fonts/space-grotesk-latin.woff2",
  weight: "500 700",
  style: "normal",
  variable: "--font-space-grotesk",
  display: "swap",
});

const spaceGroteskExt = localFont({
  src: "./fonts/space-grotesk-latin-ext.woff2",
  weight: "500 700",
  style: "normal",
  variable: "--font-space-grotesk-ext",
  display: "swap",
  preload: false,
});

const inter = localFont({
  src: "./fonts/inter-latin.woff2",
  weight: "400 700",
  style: "normal",
  variable: "--font-inter",
  display: "swap",
});

const interExt = localFont({
  src: "./fonts/inter-latin-ext.woff2",
  weight: "400 700",
  style: "normal",
  variable: "--font-inter-ext",
  display: "swap",
  preload: false,
});

const jetbrainsMono = localFont({
  src: "./fonts/jetbrains-mono-latin.woff2",
  weight: "400 700",
  style: "normal",
  variable: "--font-jetbrains-mono",
  display: "swap",
});

const jetbrainsMonoExt = localFont({
  src: "./fonts/jetbrains-mono-latin-ext.woff2",
  weight: "400 700",
  style: "normal",
  variable: "--font-jetbrains-mono-ext",
  display: "swap",
  preload: false,
});

const SITE_URL = (process.env.SITE_URL ?? "https://right2solve.com").replace(/\/+$/, "");

export const metadata: Metadata = {
  metadataBase: new URL(SITE_URL),
  title: {
    default: "right2solve — Formal Verification Benchmark & Passive Web/SRE Forensic Audit",
    template: "%s | right2solve",
  },
  description:
    "Entity-blind zero-Mathlib Lean 4.35.0 formal verification benchmark (227,377 theorems, 6 kernels, 40 Tier-I papers), 52 single-class Rule R7 forensic findings, and Grade A+ counter-architecture auditing lefttosolve.com.",
  authors: [
    {
      name: "Alexander Stephen Donahue",
      url: "https://orcid.org/0009-0006-8168-9648",
    },
  ],
  creator: "Alexander Stephen Donahue",
  alternates: {
    canonical: "/",
  },
  openGraph: {
    type: "website",
    url: SITE_URL,
    siteName: "right2solve",
    title: "right2solve — Formal Verification Benchmark & Passive Web/SRE Forensic Audit",
    description:
      "6-kernel zero-Mathlib Lean 4.35.0 benchmark, interactive ORMEC dominance simulator, and 52 Rule R7 forensic findings auditing lefttosolve.com.",
  },
  twitter: {
    card: "summary_large_image",
    title: "right2solve — Formal Verification & Passive Web/SRE Forensic Audit",
    description:
      "227,377 Lean 4.35.0 theorems across 6 kernels, 52 Rule R7 findings, and interactive ORMEC simplex dominance proof.",
  },
};

/**
 * Static compile-time Schema.org WebApplication + Person JSON-LD graph.
 * Escapes `<` per Next.js JSON-LD security guidelines; zero user/upstream input.
 */
const SCHEMA_ORG_JSON_LD = JSON.stringify({
  "@context": "https://schema.org",
  "@graph": [
    {
      "@type": "WebApplication",
      "@id": `${SITE_URL}/#webapp`,
      name: "right2solve",
      url: SITE_URL,
      applicationCategory: "ScienceApplication",
      operatingSystem: "Any",
      description:
        "Solo-operated scientific benchmarking platform, zero-Mathlib Lean 4.35.0 formal verification suite, passive web/SRE forensic counter-architecture, and AMS-LaTeX white paper auditing lefttosolve.com.",
      license: [
        "https://spdx.org/licenses/Apache-2.0.html",
        "https://creativecommons.org/licenses/by/4.0/",
      ],
      codeRepository: "https://github.com/0thernes/right2solve",
      author: {
        "@id": `${SITE_URL}/#author`,
      },
    },
    {
      "@type": "Person",
      "@id": `${SITE_URL}/#author`,
      name: "Alexander Stephen Donahue",
      alternateName: "0thernes",
      jobTitle: "Independent Researcher",
      homeLocation: {
        "@type": "Place",
        name: "Spokane, WA, USA",
      },
      email: "mailto:0_0@0thernes.art",
      url: "https://0thernes.art",
      identifier: "https://orcid.org/0009-0006-8168-9648",
      sameAs: [
        "https://orcid.org/0009-0006-8168-9648",
        "https://github.com/0thernes",
        "https://0thernes.art",
      ],
    },
  ],
}).replaceAll("<", "\\u003c");

export default function RootLayout({ children }: { children: ReactNode }) {
  return (
    <html
      lang="en"
      data-voice="arena"
      className={`${spaceGrotesk.variable} ${spaceGroteskExt.variable} ${inter.variable} ${interExt.variable} ${jetbrainsMono.variable} ${jetbrainsMonoExt.variable}`}
    >
      <body className="flex min-h-dvh flex-col bg-[#050507] text-[#f5f2f0] antialiased">
        <script
          type="application/ld+json"
          dangerouslySetInnerHTML={{ __html: SCHEMA_ORG_JSON_LD }}
        />
        <a href="#main" className="skip-link">
          Skip to main content
        </a>
        <div className="hud-scanlines" aria-hidden="true" />
        <VoiceProvider>
          <TopBar />
          <LiveDeltaTicker />
          <div className="flex-1">{children}</div>
          <Footer />
        </VoiceProvider>
      </body>
    </html>
  );
}
