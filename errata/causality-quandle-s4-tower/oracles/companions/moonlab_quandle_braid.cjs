// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Classical Moonlab WASM 1.2.1 Companion (strictly OUTSIDE the Lean 4.35 trust base).
// Encodes the 4-element tetrahedral conjugation subquandle Q_4 (3-cycles in A_4 < S_4)
// vs the 4-reflection dihedral subquandle R_4(D_4) as 4-qubit (dim=16) Yang-Baxter braid
// operators R|x,y> = |y, x |> y> inside Moonlab's classical WASM state-vector simulator.

'use strict';

const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const moonlabDir = path.resolve(__dirname, '../../third_party/moonlab');
const MoonlabModule = require(path.join(moonlabDir, 'moonlab.js'));

// Tetrahedral conjugation quandle Q_4 (4 elements: 3-cycles of one conjugacy class in A_4 < S_4):
// x |> y = y^-1 x y (non-trivial, non-abelian Alexander/conjugation quandle of order 4)
const Q4_TETRA = [
  [0, 2, 3, 1],
  [3, 1, 0, 2],
  [1, 3, 2, 0],
  [2, 0, 1, 3],
];

// Dihedral D_4 4-reflection conjugation quandle (splits into two order-2 involutory components):
// r_i |> r_j = r_{2j - i mod 4}
const Q4_DIH4 = [
  [0, 2, 0, 2],
  [3, 1, 3, 1],
  [2, 0, 2, 0],
  [1, 3, 1, 3],
];

function checkYBE(table) {
  // Check set-theoretic Yang-Baxter equation R_12 R_23 R_12 = R_23 R_12 R_23 on all 4^3 = 64 triples
  let violations = 0;
  for (let x = 0; x < 4; x++) {
    for (let y = 0; y < 4; y++) {
      for (let z = 0; z < 4; z++) {
        // R(a, b) = (b, a |> b)
        // LHS: R12 -> R23 -> R12
        const [a1, b1, c1] = [y, table[x][y], z];
        const [a2, b2, c2] = [a1, c1, table[b1][c1]];
        const [lx, ly, lz] = [b2, table[a2][b2], c2];
        // RHS: R23 -> R12 -> R23
        const [d1, e1, f1] = [x, z, table[y][z]];
        const [d2, e2, f2] = [e1, table[d1][e1], f1];
        const [rx, ry, rz] = [d2, f2, table[e2][f2]];
        if (lx !== rx || ly !== ry || lz !== rz) violations++;
      }
    }
  }
  return violations;
}

function applyR(amps, table) {
  // 4-qubit state: basis index = 4*x + y (x,y in 0..3)
  const out = new Array(16).fill(null).map(() => ({ real: 0, imag: 0 }));
  for (let x = 0; x < 4; x++) {
    for (let y = 0; y < 4; y++) {
      const src = 4 * x + y;
      const nx = y;
      const ny = table[x][y];
      const dst = 4 * nx + ny;
      out[dst].real += amps[src].real;
      out[dst].imag += amps[src].imag;
    }
  }
  return out;
}

function bipartitePurity(amps) {
  // Reduced density matrix rho_A (4x4) by tracing out register B (y in 0..3)
  let traceRho2 = 0.0;
  for (let x1 = 0; x1 < 4; x1++) {
    for (let x2 = 0; x2 < 4; x2++) {
      let re = 0.0, im = 0.0;
      for (let y = 0; y < 4; y++) {
        const a = amps[4 * x1 + y];
        const b = amps[4 * x2 + y];
        // a * conj(b)
        re += a.real * b.real + a.imag * b.imag;
        im += a.imag * b.real - a.real * b.imag;
      }
      traceRho2 += re * re + im * im;
    }
  }
  return traceRho2;
}

async function main() {
  const wasmPath = path.join(moonlabDir, 'moonlab.wasm');
  const wasmSha256 = crypto.createHash('sha256').update(fs.readFileSync(wasmPath)).digest('hex');

  const mod = await MoonlabModule({
    locateFile: (f) => path.join(moonlabDir, f),
  });
  if (mod.ready) await mod.ready;

  // Allocate two 4-qubit states inside Moonlab WASM
  const STATE_STRUCT_BYTES = 128;
  const stPtrA = mod._malloc(STATE_STRUCT_BYTES);
  const stPtrB = mod._malloc(STATE_STRUCT_BYTES);
  mod._quantum_state_init(stPtrA, 4);
  mod._quantum_state_init(stPtrB, 4);

  const readAmps = (stPtr) => {
    const ampPtr = mod.HEAPU32[(stPtr >> 2) + 2];
    return mod.readComplexArray(ampPtr, 16);
  };
  const writeAmps = (stPtr, arr) => {
    const ampPtr = mod.HEAPU32[(stPtr >> 2) + 2];
    mod.writeComplexArray(ampPtr, arr);
    mod._quantum_state_normalize(stPtr);
  };

  // Construct separable product input |psi0> = (1/sqrt(2))(|0> + |2>) (x) (1/sqrt(2))(|0> + |2>)
  // Under Q4_DIH4 (D_4 reflections, metabelian): R_dih4|psi0> = |psi0> (separable, reduced purity = 1.0)
  // Under Q4_TETRA (S_4 3-cycles, non-central-by-metabelian): R_tetra|psi0> = (|0>(|0>+|1>) + |2>(|2>+|3>))/2 (entangled, reduced purity = 0.5!)
  const psi0 = new Array(16).fill(null).map(() => ({ real: 0, imag: 0 }));
  for (const x of [0, 2]) {
    for (const y of [0, 2]) {
      psi0[4 * x + y] = { real: 0.5, imag: 0.0 };
    }
  }

  // Apply R_tetra (from S_4) vs R_dih4 (from D_4)
  const psiTetra = applyR(psi0, Q4_TETRA);
  const psiDih4 = applyR(psi0, Q4_DIH4);

  writeAmps(stPtrA, psiTetra);
  writeAmps(stPtrB, psiDih4);

  const purityGlobalA = mod._quantum_state_purity(stPtrA);
  const purityGlobalB = mod._quantum_state_purity(stPtrB);
  const fidelityAB = mod._quantum_state_fidelity(stPtrA, stPtrB);

  const ampsA = readAmps(stPtrA);
  const ampsB = readAmps(stPtrB);
  const redPurityTetra = bipartitePurity(ampsA);
  const redPurityDih4 = bipartitePurity(ampsB);

  mod._quantum_state_free(stPtrA);
  mod._quantum_state_free(stPtrB);
  mod._free(stPtrA);
  mod._free(stPtrB);

  const report = {
    engine: 'moonlab-wasm-classical-companion',
    classical_companion_only: true,
    outside_lean_trust_base: true,
    moonlab_version: mod.version ? mod.version.core : '1.2.1',
    moonlab_wasm_sha256: wasmSha256,
    ybe_violations_s4_tetra_q4: checkYBE(Q4_TETRA),
    ybe_violations_dih4_reflections: checkYBE(Q4_DIH4),
    global_purity_tetra: Number(purityGlobalA.toFixed(12)),
    global_purity_dih4: Number(purityGlobalB.toFixed(12)),
    state_fidelity_tetra_vs_dih4: Number(fidelityAB.toFixed(12)),
    bipartite_reduced_purity_s4_tetra: Number(redPurityTetra.toFixed(12)),
    bipartite_reduced_purity_dih4: Number(redPurityDih4.toFixed(12)),
    entangling_contrast_detected: redPurityTetra < redPurityDih4 - 1e-6,
  };
  process.stdout.write(JSON.stringify(report, null, 2) + '\n');
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
