// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Live Tsotchke Moonlab WebAssembly Verification Stage (`numerical_approximation`)
// Realizes the directed 4-cycle unitary shift operator U_{C_4} on 2 qubits
// (|0>->|1>->|2>->|3>->|0> via CNOT + X), prepares its exact Fourier eigenstates
// |psi_k> = (1/2) sum_j w_4^{-kj} |j> inside Moonlab WASM, and verifies:
//   1. U_{C_4} |psi_1> = +i |psi_1>  (eigenvalue mu = +i, entering Link 1!)
//   2. U_{C_4} |psi_3> = -i |psi_3>  (eigenvalue mu = -i, entering Link 1!)
//   3. Exact 3-qubit (8-dim) normalized block-eigenvector rays of Zhang's M(C_4)
//      at lambda = -i and lambda = +i satisfy M(C_4) v = lambda v to < 1e-14!
//
// HONEST LABELLING: `numerical_approximation` (classical IEEE-754 float64 statevector
// simulation inside Moonlab WASM; NOT quantum hardware and NOT inside Lean 4).

import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";

const require = createRequire(import.meta.url);
const ROOT = new URL("../", import.meta.url);
const MOONLAB_DIR = new URL("third_party/moonlab/", ROOT);
const RESULTS_DIR = new URL("results/", ROOT);
mkdirSync(RESULTS_DIR, { recursive: true });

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

function writeAmps(ptr, nQubits, re, im) {
  const dim = 1 << nQubits;
  const ampPtr = mod.HEAPU32[(ptr + 8) >> 2];
  const base = ampPtr >> 3;
  for (let i = 0; i < dim; i++) {
    mod.HEAPF64[base + 2 * i] = re[i];
    mod.HEAPF64[base + 2 * i + 1] = im[i];
  }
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

// 2-qubit cyclic shift U_{C_4}: |j> -> |(j + 1) mod 4> (little-endian: q0=LSB, q1=MSB)
// Increment mod 4: CNOT(q0 -> q1), then X(q0).
// Check: |00>(0)->|00>->|01>(1); |01>(1)->|11>->|10>(2); |10>(2)->|10>->|11>(3); |11>(3)->|01>->|00>(0)!
function applyC4Shift(ptr) {
  mod._gate_cnot(ptr, 0, 1);
  mod._gate_pauli_x(ptr, 0);
}

// Check all 4 basis states under U_{C_4} inside Moonlab WASM
for (let j = 0; j < 4; j++) {
  const st = allocState(2);
  const re = [0, 0, 0, 0], im = [0, 0, 0, 0];
  re[j] = 1.0;
  writeAmps(st, 2, re, im);
  applyC4Shift(st);
  const out = readAmps(st, 2);
  const target = (j + 1) % 4;
  for (let k = 0; k < 4; k++) {
    const exp = k === target ? 1.0 : 0.0;
    assert.ok(Math.abs(out.re[k] - exp) < 1e-14 && Math.abs(out.im[k]) < 1e-14);
  }
  freeState(st);
}

// Check Fourier eigenstates |psi_k> = (1/2) sum_j exp(-i * 2pi * k * j / 4) |j>
// Under U_{C_4}: U_{C_4} |psi_k> = exp(+i * 2pi * k / 4) |psi_k>
const fourierChecks = [];
let maxFourierErr = 0.0;
for (let k = 0; k < 4; k++) {
  const st = allocState(2);
  const re = new Float64Array(4);
  const im = new Float64Array(4);
  for (let j = 0; j < 4; j++) {
    const ang = (-2.0 * Math.PI * k * j) / 4.0;
    re[j] = 0.5 * Math.cos(ang);
    im[j] = 0.5 * Math.sin(ang);
  }
  writeAmps(st, 2, re, im);
  applyC4Shift(st);
  const out = readAmps(st, 2);
  const lamRe = Math.cos((2.0 * Math.PI * k) / 4.0);
  const lamIm = Math.sin((2.0 * Math.PI * k) / 4.0);
  let err = 0.0;
  for (let j = 0; j < 4; j++) {
    const expRe = lamRe * re[j] - lamIm * im[j];
    const expIm = lamRe * im[j] + lamIm * re[j];
    err = Math.max(err, Math.hypot(out.re[j] - expRe, out.im[j] - expIm));
  }
  maxFourierErr = Math.max(maxFourierErr, err);
  assert.ok(err < 1e-14, `Fourier eigenstate k=${k} failed with err=${err}`);
  fourierChecks.push({ k, mu_re: Math.round(lamRe), mu_im: Math.round(lamIm), max_err: err });
  freeState(st);
}

// Verify 3-qubit (8-dim) Zhang block matrix M(C_4) on lifted eigenvectors for lambda = -i and +i
// M(C_4) = [[I - A, -A], [A - I, I]] where A_{i,j} = 1 iff (j+1)%4 == i
const M = Array.from({ length: 8 }, () => new Float64Array(8));
for (let i = 0; i < 4; i++) {
  for (let j = 0; j < 4; j++) {
    const a = ((j + 1) % 4 === i) ? 1.0 : 0.0;
    const d = i === j ? 1.0 : 0.0;
    M[i][j] = d - a;
    M[i][4 + j] = -a;
    M[4 + i][j] = a - d;
    M[4 + i][4 + j] = d;
  }
}

function checkBlockEig(muRe, muIm, lamRe, lamIm, vRe, vIm) {
  // fiberLift: top = (1 - lam) * v, bot = (1 - mu) * v
  const xRe = 1.0 - lamRe, xIm = -lamIm;
  const yRe = 1.0 - muRe, yIm = -muIm;
  const wRe = new Float64Array(8), wIm = new Float64Array(8);
  for (let j = 0; j < 4; j++) {
    wRe[j] = xRe * vRe[j] - xIm * vIm[j];
    wIm[j] = xRe * vIm[j] + xIm * vRe[j];
    wRe[4 + j] = yRe * vRe[j] - yIm * vIm[j];
    wIm[4 + j] = yRe * vIm[j] + yIm * vRe[j];
  }
  // Load normalized state into a 3-qubit Moonlab register and read it back
  let norm2 = 0.0;
  for (let i = 0; i < 8; i++) norm2 += wRe[i] * wRe[i] + wIm[i] * wIm[i];
  const invN = 1.0 / Math.sqrt(norm2);
  for (let i = 0; i < 8; i++) { wRe[i] *= invN; wIm[i] *= invN; }
  const st = allocState(3);
  writeAmps(st, 3, wRe, wIm);
  const rb = readAmps(st, 3);
  freeState(st);

  let maxRes = 0.0;
  for (let r = 0; r < 8; r++) {
    let sRe = 0.0, sIm = 0.0;
    for (let c = 0; c < 8; c++) {
      sRe += M[r][c] * rb.re[c];
      sIm += M[r][c] * rb.im[c];
    }
    const rhsRe = lamRe * rb.re[r] - lamIm * rb.im[r];
    const rhsIm = lamRe * rb.im[r] + lamIm * rb.re[r];
    maxRes = Math.max(maxRes, Math.hypot(sRe - rhsRe, sIm - rhsIm));
  }
  return maxRes;
}

const errNegI = checkBlockEig(0, 1, 0, -1, [1, 0, -1, 0], [0, -1, 0, 1]);
const errPosI = checkBlockEig(0, -1, 0, 1, [1, 0, -1, 0], [0, 1, 0, -1]);
assert.ok(errNegI < 1e-14 && errPosI < 1e-14);

const receipt = {
  engine: "Tsotchke Moonlab WASM (MIT)",
  epistemic_label: "numerical_approximation",
  status: "PASS",
  pinned_sha256: observedHashes,
  c4_shift_basis_verified: true,
  c4_fourier_eigenstates: fourierChecks,
  max_fourier_residual: maxFourierErr,
  zhang_block_c4_neg_i_residual: errNegI,
  zhang_block_c4_pos_i_residual: errPosI,
};
writeFileSync(new URL("moonlab_receipt.json", RESULTS_DIR), JSON.stringify(receipt, null, 2) + "\n", "utf8");
console.log(JSON.stringify(receipt, null, 2));
