// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import { useSearchParams } from "next/navigation";
import {
  createContext,
  Suspense,
  useCallback,
  useContext,
  useEffect,
  useMemo,
  useSyncExternalStore,
  type ReactNode,
} from "react";
import {
  DEFAULT_VOICE_MODE,
  isVoiceMode,
  VOICE_COPY,
  type VoiceCopyDeck,
  type VoiceMode,
} from "@/lib/voice";

const STORAGE_KEY = "r2s_voice_mode";

type Listener = () => void;
const listeners = new Set<Listener>();
let memoryVoiceMode: VoiceMode | null = null;

function emitVoiceChange(): void {
  for (const listener of listeners) {
    listener();
  }
}

function readClientVoiceMode(): VoiceMode {
  if (memoryVoiceMode !== null) {
    return memoryVoiceMode;
  }
  if (typeof window === "undefined") {
    return DEFAULT_VOICE_MODE;
  }
  try {
    const params = new URLSearchParams(window.location.search);
    const fromUrl = params.get("mode");
    if (isVoiceMode(fromUrl)) {
      memoryVoiceMode = fromUrl;
      return fromUrl;
    }
    const fromStorage = window.localStorage.getItem(STORAGE_KEY);
    if (isVoiceMode(fromStorage)) {
      memoryVoiceMode = fromStorage;
      return fromStorage;
    }
  } catch {
    // Ignore storage/URL access failures in sandboxed browsers
  }
  return DEFAULT_VOICE_MODE;
}

function subscribeVoiceStore(listener: Listener): () => void {
  listeners.add(listener);
  if (typeof window === "undefined") {
    return () => {
      listeners.delete(listener);
    };
  }
  const onStorage = (ev: StorageEvent) => {
    if (ev.key === STORAGE_KEY && isVoiceMode(ev.newValue)) {
      memoryVoiceMode = ev.newValue;
      emitVoiceChange();
    }
  };
  const onPopState = () => {
    const params = new URLSearchParams(window.location.search);
    const fromUrl = params.get("mode");
    if (isVoiceMode(fromUrl)) {
      memoryVoiceMode = fromUrl;
      try {
        window.localStorage.setItem(STORAGE_KEY, fromUrl);
      } catch {
        // Ignore storage restrictions
      }
      emitVoiceChange();
    }
  };
  window.addEventListener("storage", onStorage);
  window.addEventListener("popstate", onPopState);
  return () => {
    listeners.delete(listener);
    window.removeEventListener("storage", onStorage);
    window.removeEventListener("popstate", onPopState);
  };
}

function getServerVoiceSnapshot(): VoiceMode {
  return DEFAULT_VOICE_MODE;
}

function applyVoiceMode(next: VoiceMode, updateUrl: boolean): void {
  memoryVoiceMode = next;
  if (typeof window !== "undefined") {
    try {
      window.localStorage.setItem(STORAGE_KEY, next);
    } catch {
      // Ignore private-browsing quota errors
    }
    if (updateUrl) {
      try {
        const url = new URL(window.location.href);
        if (url.searchParams.get("mode") !== next) {
          url.searchParams.set("mode", next);
          window.history.replaceState(window.history.state, "", `${url.pathname}${url.search}${url.hash}`);
        }
      } catch {
        // Ignore history restrictions
      }
    }
  }
  emitVoiceChange();
}

export interface VoiceContextValue {
  readonly mode: VoiceMode;
  readonly copy: VoiceCopyDeck;
  readonly setMode: (next: VoiceMode) => void;
  readonly toggleMode: () => void;
}

const VoiceContext = createContext<VoiceContextValue | null>(null);

/**
 * Isolated inside <Suspense fallback={null}> so `useSearchParams()` never forces
 * whole-page dynamic rendering or breaks Next.js static prerendering.
 */
function VoiceSearchParamSync() {
  const searchParams = useSearchParams();
  const modeParam = searchParams.get("mode");

  useEffect(() => {
    if (!isVoiceMode(modeParam)) return;
    try {
      window.localStorage.setItem(STORAGE_KEY, modeParam);
    } catch {
      // Ignore storage restrictions
    }
    if (modeParam !== memoryVoiceMode) {
      applyVoiceMode(modeParam, false);
    }
  }, [modeParam]);

  return null;
}

export interface VoiceProviderProps {
  readonly children: ReactNode;
}

export function VoiceProvider({ children }: VoiceProviderProps) {
  const mode = useSyncExternalStore(
    subscribeVoiceStore,
    readClientVoiceMode,
    getServerVoiceSnapshot,
  );

  useEffect(() => {
    document.documentElement.dataset.voice = mode;
  }, [mode]);

  const setMode = useCallback((next: VoiceMode) => {
    applyVoiceMode(next, true);
  }, []);

  const toggleMode = useCallback(() => {
    const current = readClientVoiceMode();
    applyVoiceMode(current === "arena" ? "referee" : "arena", true);
  }, []);

  const value = useMemo<VoiceContextValue>(
    () => ({
      mode,
      copy: VOICE_COPY[mode],
      setMode,
      toggleMode,
    }),
    [mode, setMode, toggleMode],
  );

  return (
    <VoiceContext.Provider value={value}>
      <Suspense fallback={null}>
        <VoiceSearchParamSync />
      </Suspense>
      {children}
    </VoiceContext.Provider>
  );
}

export function useVoice(): VoiceContextValue {
  const ctx = useContext(VoiceContext);
  if (!ctx) {
    return {
      mode: DEFAULT_VOICE_MODE,
      copy: VOICE_COPY[DEFAULT_VOICE_MODE],
      setMode: () => undefined,
      toggleMode: () => undefined,
    };
  }
  return ctx;
}
