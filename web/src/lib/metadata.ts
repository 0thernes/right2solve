// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

import type { Metadata } from "next";

export interface PageMetadataInput {
  readonly title: string;
  readonly description: string;
  readonly path: `/${string}`;
  readonly ogTitle: string;
  readonly ogDescription: string;
  readonly type?: "website" | "article" | undefined;
}

/**
 * Shared route metadata builder preventing Next.js shallow `openGraph` overrides
 * from dropping `siteName` or `type` inherited from `app/layout.tsx`.
 */
export function buildPageMetadata({
  title,
  description,
  path,
  ogTitle,
  ogDescription,
  type = "website",
}: PageMetadataInput): Metadata {
  return {
    title,
    description,
    alternates: {
      canonical: path,
    },
    openGraph: {
      type,
      siteName: "right2solve",
      url: path,
      title: ogTitle,
      description: ogDescription,
    },
  };
}
