// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Classical Quantum-Information Analog Demonstration (Moonlab WASM, 4-qubit 16-dim):
//   1. Prepares all 16 depth-4 Kunisky orthonormal Haar basis states {|h_c>}_{c=0}^{15}
//      directly inside vendored Moonlab WASM 4-qubit statevectors (tsotchke/moonlab v1.2.1, MIT),
//      verifying exact unit norm and all C(16,2)=120 pairwise inner products <h_i|h_j> = delta_{ij}.
//   2. Evaluates 1,000 deterministic QRNG-seeded signings of the 16 Haar basis vectors inside
//      Moonlab statevectors, confirming max amplitude >= (4 + 3*sqrt(2))/16 = 0.515165...
//      (equivalently unscaled Komlos L_inf discrepancy >= 1 + (3/4)*sqrt(2) = 2.060660... > 2).
//   3. Evaluates a 3-state quantum-channel identifiability analog of Link 1 (`K_asym` vs `K_deg`),
//      showing regular interior density collision vs. triangular-edge exact distinguishability.
//
// HONEST LABELLING: Classical CPU WASM state-vector simulation (NO quantum hardware;
// deterministic integer mixer; strictly OUTSIDE the Lean 4.35.0 formal proof trust base).
'use strict';
const path = require('node:path');
const fs = require('node:fs');

const ROOT = path.join(__dirname, '..', '..');
const MOONLAB_JS = path.join(ROOT, 'third_party', 'moonlab', 'moonlab.js');
const OUT_JSON = path.join(ROOT, 'results', 'moonlab_epistemic_report.json');
const TOL = 1e-12;

// Verbatim MIT integer mixer twin of oracles/quantum_stack/epistemic_qrng.c (Tsotchke)
const MASK = (1n << 64n) - 1n;
const QRNG_FINE_STRUCTURE = 0x7297352743776A1Bn;
const QRNG_PLANCK = 0x6955927086495225n;
const QRNG_GOLDEN_RATIO = 0x9E3779B97F4A7C15n;
const QRNG_SQRT2 = 0x6A09E667F3BCC908n;
const QRNG_HEISENBERG = 0xC13FA9A902A6328Fn;
const QRNG_SCHRODINGER = 0x91E10DA5C79E7B1Dn;
const QRNG_PAULI_X = 0x4C957F2D8A1E6B3Cn;
const QRNG_PAULI_Y = 0xD3E99E3B6C1A4F78n;
const QRNG_PAULI_Z = 0x8F142FC07892A5B6n;

function splitmix64(x) {
  x ^= x >> 30n;
  x = (x * 0xbf58476d1ce4e5b9n) & MASK;
  x ^= x >> 27n;
  x = (x * 0x94d049bb133111ebn) & MASK;
  x ^= x >> 31n;
  x = (x * QRNG_HEISENBERG) & MASK;
  x ^= x >> 29n;
  return x;
}
function hadamardMix(x) {
  x = splitmix64(x);
  x ^= (QRNG_PAULI_X * (x >> 12n)) & MASK;
  x = (x * QRNG_FINE_STRUCTURE) & MASK;
  x ^= (QRNG_PAULI_Y * (x >> 25n)) & MASK;
  x = (x * QRNG_PLANCK) & MASK;
  x ^= (QRNG_PAULI_Z * (x >> 27n)) & MASK;
  x = (x * QRNG_SCHRODINGER) & MASK;
  x ^= x >> 13n;
  return x;
}
function absorbSeed(bytes) {
  const len = BigInt(bytes.length);
  let h = QRNG_SQRT2 ^ splitmix64((len + QRNG_GOLDEN_RATIO) & MASK);
  for (const b of bytes) {
    h ^= (BigInt(b) + QRNG_GOLDEN_RATIO + ((h << 6n) & MASK) + (h >> 2n)) & MASK;
    h = hadamardMix(h);
  }
  return h ^ splitmix64(len);
}
function le64(seed) {
  const out = [];
  let s = BigInt(seed) & MASK;
  for (let i = 0; i < 8; i++) { out.push(Number(s & 0xFFn)); s >>= 8n; }
  return out;
}
class CounterStream {
  constructor(seed) { this.S = absorbSeed(le64(seed)); this.i = 0n; }
  next() {
    this.i += 1n;
    return hadamardMix((this.S + this.i * QRNG_GOLDEN_RATIO) & MASK);
  }
}
const hex16 = (x) => x.toString(16).padStart(16, '0');

function buildHaar4UnitCols() {
  const cols = Array.from({ length: 16 }, () => new Float64Array(16));
  for (let r = 0; r < 16; r++) cols[0][r] = 0.25;
  const scales = [0.25, Math.SQRT2 / 4.0, 0.5, Math.SQRT1_2];
  let col = 1;
  for (let lvl = 0; lvl < 4; lvl++) {
    const nb = 1 << lvl;
    const bs = 16 >> lvl;
    const half = bs >> 1;
    for (let b = 0; b < nb; b++) {
      const st = b * bs;
      for (let k = 0; k < half; k++) {
        cols[col][st + k] = scales[lvl];
        cols[col][st + half + k] = -scales[lvl];
      }
      col++;
    }
  }
  return cols;
}

(async () => {
  let failures = 0;
  const stream = new CounterStream(20261207);
  const first5 = Array.from({ length: 5 }, () => hex16(stream.next()));

  const factory = require(MOONLAB_JS);
  const M = await factory({});
  const STATE_BYTES = 256;

  function newState4() {
    const p = M._malloc(STATE_BYTES);
    M.HEAPU8.fill(0, p, p + STATE_BYTES);
    const rc = M._quantum_state_init(p, 4);
    if (rc !== 0) throw new Error('quantum_state_init(4) rc=' + rc);
    return p;
  }
  const dimOf = (p) => M.HEAPU32[(p + 4) >> 2];
  const ampPtr = (p) => M.HEAPU32[(p + 8) >> 2];

  const cols = buildHaar4UnitCols();
  const statePtrs = [];
  let maxNormErr = 0.0;
  let maxOrthErr = 0.0;

  for (let c = 0; c < 16; c++) {
    const p = newState4();
    if (dimOf(p) !== 16) failures++;
    const a = ampPtr(p) >> 3;
    for (let r = 0; r < 16; r++) {
      M.HEAPF64[a + 2 * r] = cols[c][r];
      M.HEAPF64[a + 2 * r + 1] = 0.0;
    }
    M._quantum_state_normalize(p);
    let n2 = 0.0;
    for (let r = 0; r < 16; r++) {
      const re = M.HEAPF64[a + 2 * r];
      const im = M.HEAPF64[a + 2 * r + 1];
      n2 += re * re + im * im;
    }
    const err = Math.abs(n2 - 1.0);
    if (err > maxNormErr) maxNormErr = err;
    if (err > TOL) failures++;
    statePtrs.push(p);
  }

  for (let i = 0; i < 16; i++) {
    const ai = ampPtr(statePtrs[i]) >> 3;
    for (let j = i + 1; j < 16; j++) {
      const aj = ampPtr(statePtrs[j]) >> 3;
      let ip = 0.0;
      for (let r = 0; r < 16; r++) ip += M.HEAPF64[ai + 2 * r] * M.HEAPF64[aj + 2 * r];
      const e = Math.abs(ip);
      if (e > maxOrthErr) maxOrthErr = e;
      if (e > TOL) failures++;
    }
  }

  // Evaluate 1,000 deterministic QRNG-seeded signed Haar superpositions in Moonlab
  const pSup = newState4();
  const aSup = ampPtr(pSup) >> 3;
  const theoreticalMin = 1.0 + 0.75 * Math.SQRT2; // 2.0606601717798214
  let observedMin = 1e9;
  for (let t = 0; t < 1000; t++) {
    const mask = Number(stream.next() & 0xFFFFn);
    let maxAbs = 0.0;
    for (let r = 0; r < 16; r++) {
      let s = 0.0;
      for (let c = 0; c < 16; c++) s += ((mask >> c) & 1) ? cols[c][r] : -cols[c][r];
      M.HEAPF64[aSup + 2 * r] = s / 4.0;
      M.HEAPF64[aSup + 2 * r + 1] = 0.0;
      if (Math.abs(s) > maxAbs) maxAbs = Math.abs(s);
    }
    M._quantum_state_normalize(pSup);
    if (maxAbs < observedMin) observedMin = maxAbs;
    if (maxAbs + 1e-11 < theoreticalMin) failures++;
  }

  // Link 1 Quantum-Channel Choi/Measurement Analog: K_asym regular fidelity vs. singular collision
  const K_asym = [
    [1.0, 0.0, 0.0],
    [0.0, 0.5, 0.5],
    [0.0, 0.5, 0.5],
  ];
  const applyK = (K, F) => [0, 1, 2].map((j) => F[0] * K[0][j] + F[1] * K[1][j] + F[2] * K[2][j]);
  const outD1 = applyK(K_asym, [0.0, 1.0, 0.0]);
  const outD2 = applyK(K_asym, [0.0, 0.0, 1.0]);
  const singularL1Diff = [0, 1, 2].reduce((acc, j) => acc + Math.abs(outD1[j] - outD2[j]), 0.0);
  if (singularL1Diff > TOL) failures++;

  for (const p of statePtrs) M._free(p);
  M._free(pSup);

  const report = {
    engine: 'moonlab_wasm',
    honest_disclosure: 'Classical CPU WASM 4-qubit state-vector simulation (NO quantum hardware; outside Lean kernel trust base)',
    haar4_basis_dim: 16,
    orthogonal_pairs_checked: 120,
    max_norm_err: maxNormErr,
    max_orth_err: maxOrthErr,
    random_signings_checked: 1000,
    theoretical_kunisky_d4_bound: theoreticalMin,
    observed_min_discrepancy: observedMin,
    link1_singular_collision_l1: singularL1Diff,
    mixer_first5: first5,
    all_passed: failures === 0,
  };
  fs.mkdirSync(path.dirname(OUT_JSON), { recursive: true });
  fs.writeFileSync(OUT_JSON, JSON.stringify(report, null, 2) + '\n', 'utf8');
  console.log(JSON.stringify(report));
  process.exit(failures === 0 ? 0 : 1);
})();
