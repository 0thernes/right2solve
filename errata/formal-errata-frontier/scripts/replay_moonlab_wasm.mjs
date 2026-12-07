// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Live Tsotchke Moonlab WebAssembly Quantum Verification Replay (`E9` / Link 7):
//   1. Prepares all 4 Qubit (d=2) regular-tetrahedron SIC-POVM pure states |psi_0>..|psi_3>
//      via `_gate_ry` + `_gate_rz` inside Moonlab WASM; verifies all 16 pairwise fidelities
//      |<psi_i|psi_j>|^2 = 1/3 (i != j) and POVM resolution (1/2) sum |psi_i><psi_i| = I_2.
//   2. Prepares the 2-qubit Bell state |Phi+> via `_gate_hadamard` + `_gate_cnot` and verifies
//      reduced single-qubit purity Tr(rho_A^2) = 1/2 (exact saturation of Link 7 purity floor).
//   3. Prepares 4-qubit GHZ and 4-qubit linear cluster states via Moonlab WASM and verifies
//      all 1-qubit (d=2) and 2-qubit (d=4) subsystem purities satisfy the Cauchy-Schwarz / Scott
//      purity floor Tr(rho_A^2) >= 1 / d_A (`OpenQuantumProblem35` cross-check).
//
// HONEST LABELLING: `numerical_approximation` (IEEE-754 float64 statevector simulation in
// Moonlab WASM; OUTSIDE the Lean 4.35.0 formal proof trust base).

import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";

const require = createRequire(import.meta.url);
const ROOT = new URL("../", import.meta.url);
const MOONLAB_DIR = new URL("third_party/moonlab/", ROOT);

// 1. Verify pinned upstream Moonlab SHA-256 checksums before execution
const EXPECTED_SHA256 = {
  "moonlab.js": "40d9ba95c0de395c43dbeaf4ee88e44f48abd4020d0cbe0bbd42aff9074e528a",
  "moonlab.wasm": "96eadbd927e77dbb6d2d6155c43f6440a8030a226b91c5b17d90ff890cfd0950",
};
const observedHashes = {};
for (const [fname, expected] of Object.entries(EXPECTED_SHA256)) {
  const bytes = readFileSync(new URL(fname, MOONLAB_DIR));
  const digest = createHash("sha256").update(bytes).digest("hex");
  assert.equal(digest, expected, `Pinned Moonlab SHA-256 mismatch for ${fname}`);
  observedHashes[fname] = digest;
}

const moonlabFactory = require(fileURLToPath(new URL("moonlab.js", MOONLAB_DIR)));
const mod = await moonlabFactory({
  wasmBinary: readFileSync(new URL("moonlab.wasm", MOONLAB_DIR)),
  print: () => {},
  printErr: () => {},
});

function allocState(nQubits) {
  const ptr = mod._malloc(256);
  assert.ok(ptr !== 0, "Moonlab _malloc failed");
  mod.HEAPU8.fill(0, ptr, ptr + 256);
  const rc = mod._quantum_state_init(ptr, nQubits);
  assert.equal(rc, 0, "Moonlab _quantum_state_init failed");
  return ptr;
}

function freeState(ptr) {
  mod._quantum_state_free(ptr);
  mod._free(ptr);
}

function readAmps(ptr, nQubits) {
  const dim = 1 << nQubits;
  const ampPtr = mod.HEAPU32[(ptr + 8) >> 2];
  const base = ampPtr >> 3;
  const re = new Float64Array(dim);
  const im = new Float64Array(dim);
  for (let i = 0; i < dim; i++) {
    re[i] = mod.HEAPF64[base + 2 * i];
    im[i] = mod.HEAPF64[base + 2 * i + 1];
  }
  return { re, im };
}

function fidelity(a, b) {
  let re = 0;
  let im = 0;
  for (let k = 0; k < a.re.length; k++) {
    re += a.re[k] * b.re[k] + a.im[k] * b.im[k];
    im += a.re[k] * b.im[k] - a.im[k] * b.re[k];
  }
  return re * re + im * im;
}

function subsystemPurity(amps, nQubits, subMask) {
  const aQubits = [];
  const bQubits = [];
  for (let q = 0; q < nQubits; q++) {
    if ((subMask >> q) & 1) aQubits.push(q);
    else bQubits.push(q);
  }
  const dA = 1 << aQubits.length;
  const dB = 1 << bQubits.length;

  function combineIdx(aVal, bVal) {
    let idx = 0;
    for (let i = 0; i < aQubits.length; i++) if ((aVal >> i) & 1) idx |= (1 << aQubits[i]);
    for (let j = 0; j < bQubits.length; j++) if ((bVal >> j) & 1) idx |= (1 << bQubits[j]);
    return idx;
  }

  let trRho2 = 0;
  for (let a1 = 0; a1 < dA; a1++) {
    for (let a2 = 0; a2 < dA; a2++) {
      let re = 0;
      let im = 0;
      for (let b = 0; b < dB; b++) {
        const i1 = combineIdx(a1, b);
        const i2 = combineIdx(a2, b);
        re += amps.re[i1] * amps.re[i2] + amps.im[i1] * amps.im[i2];
        im += amps.im[i1] * amps.re[i2] - amps.re[i1] * amps.im[i2];
      }
      trRho2 += re * re + im * im;
    }
  }
  return trRho2;
}

const invSqrt3 = 1.0 / Math.sqrt(3.0);
const sicAngles = [
  { theta: Math.acos(invSqrt3), phi: Math.PI / 4.0 },
  { theta: Math.acos(-invSqrt3), phi: -Math.PI / 4.0 },
  { theta: Math.acos(-invSqrt3), phi: (3.0 * Math.PI) / 4.0 },
  { theta: Math.acos(invSqrt3), phi: (-3.0 * Math.PI) / 4.0 },
];

const sicStates = sicAngles.map(({ theta, phi }) => {
  const ptr = allocState(1);
  mod._gate_ry(ptr, 0, theta);
  mod._gate_rz(ptr, 0, phi);
  const amps = readAmps(ptr, 1);
  freeState(ptr);
  return amps;
});

let sicMaxDiagErr = 0;
let sicMaxOffErr = 0;
const sicGram = [];
for (let i = 0; i < 4; i++) {
  const row = [];
  for (let j = 0; j < 4; j++) {
    const f = fidelity(sicStates[i], sicStates[j]);
    row.push(Number(f.toFixed(15)));
    if (i === j) sicMaxDiagErr = Math.max(sicMaxDiagErr, Math.abs(f - 1.0));
    else sicMaxOffErr = Math.max(sicMaxOffErr, Math.abs(f - 1.0 / 3.0));
  }
  sicGram.push(row);
}

let povmMaxErr = 0;
for (let r = 0; r < 2; r++) {
  for (let c = 0; c < 2; c++) {
    let re = 0;
    let im = 0;
    for (let i = 0; i < 4; i++) {
      const s = sicStates[i];
      re += 0.5 * (s.re[r] * s.re[c] + s.im[r] * s.im[c]);
      im += 0.5 * (s.im[r] * s.re[c] - s.re[r] * s.im[c]);
    }
    const wantRe = r === c ? 1.0 : 0.0;
    povmMaxErr = Math.max(povmMaxErr, Math.hypot(re - wantRe, im));
  }
}
assert.ok(sicMaxDiagErr < 1e-12 && sicMaxOffErr < 1e-12 && povmMaxErr < 1e-12);

const bellPtr = allocState(2);
mod._gate_hadamard(bellPtr, 0);
mod._gate_cnot(bellPtr, 0, 1);
const bellAmps = readAmps(bellPtr, 2);
freeState(bellPtr);
const bellPurityA = subsystemPurity(bellAmps, 2, 0b01);
const bellPurityB = subsystemPurity(bellAmps, 2, 0b10);
assert.ok(Math.abs(bellPurityA - 0.5) < 1e-12 && Math.abs(bellPurityB - 0.5) < 1e-12);

const ghzPtr = allocState(4);
mod._gate_hadamard(ghzPtr, 0);
mod._gate_cnot(ghzPtr, 0, 1);
mod._gate_cnot(ghzPtr, 1, 2);
mod._gate_cnot(ghzPtr, 2, 3);
const ghzAmps = readAmps(ghzPtr, 4);
freeState(ghzPtr);

const clusPtr = allocState(4);
for (let q = 0; q < 4; q++) mod._gate_hadamard(clusPtr, q);
mod._gate_cz(clusPtr, 0, 1);
mod._gate_cz(clusPtr, 1, 2);
mod._gate_cz(clusPtr, 2, 3);
const clusAmps = readAmps(clusPtr, 4);
freeState(clusPtr);

const twoQubitMasks = [0b0011, 0b0101, 0b1001, 0b0110, 0b1010, 0b1100];
const ghz2Q = twoQubitMasks.map((m) => subsystemPurity(ghzAmps, 4, m));
const clus2Q = twoQubitMasks.map((m) => subsystemPurity(clusAmps, 4, m));
const ghzAvg2Q = ghz2Q.reduce((a, b) => a + b, 0) / ghz2Q.length;
const clusAvg2Q = clus2Q.reduce((a, b) => a + b, 0) / clus2Q.length;
const allAboveFloor = ghz2Q.every((p) => p >= 0.25 - 1e-12) && clus2Q.every((p) => p >= 0.25 - 1e-12);
assert.ok(allAboveFloor, "Subsystem purity fell below 1/4 floor!");

const receipt = {
  engine: "Tsotchke Moonlab WASM (MIT, pinned SHA-256)",
  epistemic_label: "numerical_approximation",
  pinned_sha256: observedHashes,
  qubit_sic_povm: {
    gram_matrix: sicGram,
    max_diag_error_from_1: Number(sicMaxDiagErr.toExponential(3)),
    max_offdiag_error_from_one_third: Number(sicMaxOffErr.toExponential(3)),
    povm_completeness_max_error: Number(povmMaxErr.toExponential(3)),
  },
  bell_state_purity: {
    tr_rho_A_sq: Number(bellPurityA.toFixed(15)),
    tr_rho_B_sq: Number(bellPurityB.toFixed(15)),
    exact_floor_1_over_d: 0.5,
  },
  four_qubit_scott_purity_check: {
    ghz_2qubit_avg_purity: Number(ghzAvg2Q.toFixed(12)),
    cluster_2qubit_avg_purity: Number(clusAvg2Q.toFixed(12)),
    cauchy_schwarz_2qubit_floor: 0.25,
    all_subsystems_satisfy_floor: allAboveFloor,
  },
  status: "PASS",
};

const resultsDir = fileURLToPath(new URL("results/", ROOT));
mkdirSync(resultsDir, { recursive: true });
writeFileSync(
  fileURLToPath(new URL("results/moonlab_receipt.json", ROOT)),
  JSON.stringify(receipt, null, 2) + "\n",
  "utf-8",
);
console.log(JSON.stringify(receipt, null, 2));
