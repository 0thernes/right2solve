# 0002. Tailwind CSS v4 + Cyber-Crimson CSS Tokens over Bootstrap

- **Status:** Accepted
- **Date:** 2026-12-05
- **Decider:** Alexander Stephen Donahue (`0thernes`)

## Context

The visual system ("Combo A + B Hybrid") requires a pitch-black obsidian (`#050507`, `#0B0B10`, `#12121A`), blood/plasma crimson (`#DC143C`, `#FF1E38`), bone-white (`#F5F2F0`), and steel (`#94A3B8`) cyber-forensic HUD alongside Three.js WebGL canvases, ECharts tooltips, KaTeX math blocks, WCAG AA+ contrast, and `prefers-reduced-motion` safety.

## Decision

Use **Tailwind CSS v4 (`@tailwindcss/postcss`)** layered cleanly over custom semantic CSS design tokens (`globals.css` / `cyber-tokens.css`) and self-hosted `next/font/google` typography (`Space Grotesk`, `Inter`, `JetBrains Mono`) + self-hosted KaTeX CSS.

## Alternatives Considered

- **Bootstrap 5 + Sass Overrides:** Ships opinionated light-mode component defaults and global selectors that fight dark-HUD layering, WebGL canvas positioning, and modern tree-shaking.

## Consequences

- Zero unused framework CSS shipped, zero CSS specificity conflicts, deterministic WCAG AA+ contrast tokens, and strict CSP `style-src` compatibility without external font CDN fetches.
