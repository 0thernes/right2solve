// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

"use client";

import { OrbitControls } from "@react-three/drei";
import { Canvas, useFrame, useThree } from "@react-three/fiber";
import { type ComponentRef, useEffect, useMemo, useRef } from "react";
import * as THREE from "three";
import {
  LTS_CLOUD_SEGMENTS,
  SIX_KERNELS,
  type CameraPreset,
  type LatticePaperNode,
} from "@/components/three/LatticeFallbackSvg";

export interface VerificationLatticeSceneProps {
  readonly nodes: readonly LatticePaperNode[];
  readonly selectedNodeId: string | null;
  readonly onSelectNode: (node: LatticePaperNode) => void;
  readonly preset: CameraPreset;
  readonly paused: boolean;
  readonly onContextLost?: (() => void) | undefined;
}

const CAMERA_PRESETS: Readonly<
  Record<CameraPreset, { pos: readonly [number, number, number]; target: readonly [number, number, number] }>
> = {
  fortress_vs_swarm: { pos: [0, 2.2, 8.4], target: [0, 0, 0] },
  six_kernel_shells: { pos: [0.4, 1.35, 4.35], target: [0, 0, 0] },
  signal_decay: { pos: [5.4, 4.2, 6.2], target: [0, 0, 0] },
};

function createSeededRandom(seed: number): () => number {
  let s = seed >>> 0;
  return () => {
    s = (s + 0x6d2b79f5) >>> 0;
    let t = Math.imul(s ^ (s >>> 15), 1 | s);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function fibonacciSpherePositions(count: number, radius: number): Array<[number, number, number]> {
  const goldenAngle = Math.PI * (3 - Math.sqrt(5));
  const out: Array<[number, number, number]> = [];
  for (let i = 0; i < count; i += 1) {
    const y = 1 - (i / Math.max(1, count - 1)) * 2;
    const rAtY = Math.sqrt(Math.max(0, 1 - y * y));
    const theta = goldenAngle * i;
    out.push([
      Math.cos(theta) * rAtY * radius,
      y * radius,
      Math.sin(theta) * rAtY * radius,
    ]);
  }
  return out;
}

function CameraRig({
  preset,
  paused,
}: {
  readonly preset: CameraPreset;
  readonly paused: boolean;
}) {
  const { camera } = useThree();
  const controlsRef = useRef<ComponentRef<typeof OrbitControls>>(null);
  const desiredPos = useMemo(() => new THREE.Vector3(...CAMERA_PRESETS[preset].pos), [preset]);
  const desiredTarget = useMemo(() => new THREE.Vector3(...CAMERA_PRESETS[preset].target), [preset]);
  const transitioningRef = useRef(false);

  useEffect(() => {
    transitioningRef.current = true;
  }, [preset]);

  useFrame((_, delta) => {
    if (paused) return;
    if (transitioningRef.current) {
      const alpha = Math.min(1, delta * 3.2);
      camera.position.lerp(desiredPos, alpha);
      if (controlsRef.current) {
        controlsRef.current.target.lerp(desiredTarget, alpha);
        controlsRef.current.update();
      }
      if (camera.position.distanceTo(desiredPos) < 0.04) {
        transitioningRef.current = false;
      }
    }
  });

  return (
    <OrbitControls
      ref={controlsRef}
      enableDamping
      dampingFactor={0.07}
      enablePan={false}
      minDistance={3.2}
      maxDistance={13}
      autoRotate={!paused}
      autoRotateSpeed={0.35}
      onStart={() => {
        transitioningRef.current = false;
      }}
    />
  );
}

function KernelFortress({
  nodes,
  selectedNodeId,
  onSelectNode,
  preset,
  paused,
}: VerificationLatticeSceneProps) {
  const groupRef = useRef<THREE.Group>(null);
  const nodePositions = useMemo(() => fibonacciSpherePositions(nodes.length, 2.55), [nodes.length]);

  useEffect(() => {
    return () => {
      document.body.style.cursor = "auto";
    };
  }, []);

  useFrame((_, delta) => {
    if (paused || !groupRef.current) return;
    groupRef.current.rotation.y += delta * 0.14;
    groupRef.current.rotation.x += delta * 0.03;
  });

  return (
    <group ref={groupRef}>
      {/* Glowing Crimson Core */}
      <mesh>
        <icosahedronGeometry args={[0.62, 1]} />
        <meshStandardMaterial
          color="#ff1e38"
          emissive="#dc143c"
          emissiveIntensity={1.35}
          roughness={0.2}
          metalness={0.65}
        />
      </mesh>

      {/* 6 Concentric Translucent Verification Kernel Shells */}
      {SIX_KERNELS.map((kernel, idx) => (
        <mesh
          key={kernel.name}
          rotation={[idx * 0.35, idx * 0.55, 0]}
        >
          <icosahedronGeometry args={[kernel.radius, idx % 2 === 0 ? 1 : 0]} />
          <meshStandardMaterial
            color={kernel.color}
            emissive={kernel.color}
            emissiveIntensity={preset === "six_kernel_shells" ? 0.55 : 0.28}
            wireframe
            transparent
            opacity={preset === "six_kernel_shells" ? 0.62 : 0.36}
          />
        </mesh>
      ))}

      {/* 40 Clickable Tier-I Paper Nodes */}
      {nodes.map((node, idx) => {
        const pos = nodePositions[idx] ?? [0, 0, 2.55];
        const isSelected = selectedNodeId === node.id;
        return (
          <mesh
            key={node.id}
            position={pos}
            scale={isSelected ? 1.65 : 1}
            onClick={(ev) => {
              ev.stopPropagation();
              onSelectNode(node);
            }}
            onPointerOver={(ev) => {
              ev.stopPropagation();
              document.body.style.cursor = "pointer";
            }}
            onPointerOut={() => {
              document.body.style.cursor = "auto";
            }}
          >
            <octahedronGeometry args={[0.11, 0]} />
            <meshStandardMaterial
              color={isSelected ? "#f5f2f0" : node.zero_mathlib ? "#ff4d6d" : "#fbbf24"}
              emissive={isSelected ? "#ff1e38" : node.zero_mathlib ? "#dc143c" : "#f59e0b"}
              emissiveIntensity={isSelected ? 2.2 : 0.95}
              roughness={0.25}
              metalness={0.45}
            />
          </mesh>
        );
      })}
    </group>
  );
}

function LtsDebrisCloud({
  preset,
  paused,
}: {
  readonly preset: CameraPreset;
  readonly paused: boolean;
}) {
  const cloudRef = useRef<THREE.Points>(null);

  const { positions, colors } = useMemo(() => {
    const rand = createSeededRandom(20261205);
    const total = 1400;
    const posArr = new Float32Array(total * 3);
    const colArr = new Float32Array(total * 3);
    const colorTmp = new THREE.Color();

    for (let i = 0; i < total; i += 1) {
      const pct = (i / total) * 100;
      let seg: (typeof LTS_CLOUD_SEGMENTS)[number] = LTS_CLOUD_SEGMENTS[0];
      let acc = 0;
      for (const candidate of LTS_CLOUD_SEGMENTS) {
        acc += candidate.share;
        if (pct <= acc) {
          seg = candidate;
          break;
        }
      }

      const theta = rand() * Math.PI * 2;
      const phi = Math.acos(2 * rand() - 1);
      const isConfirmed = seg.key === "confirmed";
      const radius = isConfirmed ? 3.15 + rand() * 0.55 : 3.85 + rand() * 2.85;

      posArr[i * 3] = radius * Math.sin(phi) * Math.cos(theta);
      posArr[i * 3 + 1] = radius * Math.cos(phi) * (isConfirmed ? 0.85 : 0.62);
      posArr[i * 3 + 2] = radius * Math.sin(phi) * Math.sin(theta);

      colorTmp.set(seg.color);
      colArr[i * 3] = colorTmp.r;
      colArr[i * 3 + 1] = colorTmp.g;
      colArr[i * 3 + 2] = colorTmp.b;
    }

    return { positions: posArr, colors: colArr };
  }, []);

  useFrame((state, delta) => {
    if (paused || !cloudRef.current) return;
    cloudRef.current.rotation.y -= delta * 0.045;
    const mat = cloudRef.current.material as THREE.PointsMaterial;
    const pulse = preset === "signal_decay" ? 0.14 + Math.sin(state.clock.elapsedTime * 2.4) * 0.03 : 0.095;
    mat.size = preset === "six_kernel_shells" ? 0.065 : pulse;
    mat.opacity = preset === "six_kernel_shells" ? 0.35 : 0.88;
  });

  return (
    <points ref={cloudRef}>
      <bufferGeometry>
        <bufferAttribute attach="attributes-position" args={[positions, 3]} />
        <bufferAttribute attach="attributes-color" args={[colors, 3]} />
      </bufferGeometry>
      <pointsMaterial
        size={0.095}
        vertexColors
        transparent
        opacity={0.88}
        sizeAttenuation
        depthWrite={false}
      />
    </points>
  );
}

function WebGLContextGuard({
  onContextLost,
}: {
  readonly onContextLost?: (() => void) | undefined;
}) {
  const { gl } = useThree();

  useEffect(() => {
    const canvas = gl.domElement;
    const handleContextLost = (ev: Event) => {
      ev.preventDefault();
      onContextLost?.();
    };
    canvas.addEventListener("webglcontextlost", handleContextLost, false);
    return () => {
      canvas.removeEventListener("webglcontextlost", handleContextLost, false);
    };
  }, [gl, onContextLost]);

  return null;
}

export default function VerificationLatticeScene(props: VerificationLatticeSceneProps) {
  return (
    <Canvas
      dpr={[1, 1.75]}
      frameloop={props.paused ? "demand" : "always"}
      camera={{ position: [0, 2.2, 8.4], fov: 46, near: 0.1, far: 100 }}
      gl={{ antialias: true, powerPreference: "high-performance", alpha: true }}
      className="h-full w-full"
    >
      <color attach="background" args={["#050507"]} />
      <ambientLight intensity={0.45} />
      <pointLight position={[6, 6, 6]} intensity={2.4} color="#ff4d6d" />
      <pointLight position={[-6, -4, -5]} intensity={1.1} color="#f59e0b" />
      <WebGLContextGuard onContextLost={props.onContextLost} />
      <KernelFortress {...props} />
      <LtsDebrisCloud preset={props.preset} paused={props.paused} />
      <CameraRig preset={props.preset} paused={props.paused} />
    </Canvas>
  );
}
