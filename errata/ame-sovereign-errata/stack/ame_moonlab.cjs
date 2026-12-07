// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Stage 1 of the Classical Quantum-Information Demonstration:
// 6-Qubit (2^6 = 64-dim) Moonlab Classical State-Vector Simulation of our
// Lean-verified 5-wheel graph state |W_5> (AME(6, 2) perfect tensor / [[6,0,4]]_2 QECC).
//
// HONEST LABELLING:
//   * Moonlab (tsotchke/moonlab v1.2.1, vendored prebuilt WASM, MIT) runs as a
//     CLASSICAL STATE-VECTOR SIMULATOR on the CPU under Node.js.
//     No quantum hardware is used, and this simulation is strictly OUTSIDE the
//     Lean 4.35.0 formal proof trust base.
//   * Pseudo-random local SU(2)^6 unitaries use deterministic 64-bit integer mixers
//     from tsotchke/quantum_rng (NOT quantum randomness).
//
// Run:  node stack/ame_moonlab.cjs
'use strict';
const path = require('node:path');
const fs = require('node:fs');

const ROOT = path.join(__dirname, '..');
const MOONLAB_JS = path.join(ROOT, 'third_party', 'moonlab', 'moonlab.js');
const OUT_JSON = path.join(ROOT, 'results', 'moonlab_ame6_report.json');
const TOL = 1e-12;
const N_LOCAL_UNITARIES = 50;

// Deterministic integer mixer stream (JS BigInt twin of stack/ame_qrng.c, MIT Tsotchke)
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
  unit() { return Number(this.next() >> 11n) / 9007199254740992; }
  angle() { return 2.0 * Math.PI * this.unit(); }
}
const hex16 = (x) => x.toString(16).padStart(16, '0');

const W5_EDGES = [
  [0, 1], [1, 2], [2, 3], [3, 4], [4, 0],
  [0, 5], [1, 5], [2, 5], [3, 5], [4, 5],
];

function buildW5Amps() {
  const amps = new Array(64);
  for (let x = 0; x < 64; x++) {
    let parity = 0;
    for (const [u, v] of W5_EDGES) {
      parity ^= ((x >> u) & 1) & ((x >> v) & 1);
    }
    amps[x] = [parity === 0 ? 0.125 : -0.125, 0.0];
  }
  return amps;
}

function all20Cuts() {
  const cuts = [];
  for (let a = 0; a < 6; a++) {
    for (let b = a + 1; b < 6; b++) {
      for (let c = b + 1; c < 6; c++) {
        const s = [a, b, c];
        const sc = [0, 1, 2, 3, 4, 5].filter((q) => !s.includes(q));
        cuts.push([s, sc]);
      }
    }
  }
  return cuts;
}

function mergeCut(s, sc, u, v) {
  let idx = 0;
  for (let i = 0; i < 3; i++) idx |= ((u >> i) & 1) << s[i];
  for (let i = 0; i < 3; i++) idx |= ((v >> i) & 1) << sc[i];
  return idx;
}

function cutPurityAndMMError(amps, s, sc) {
  let purity = 0.0;
  let maxEntryErr = 0.0;
  for (let u = 0; u < 8; u++) {
    for (let w = 0; w < 8; w++) {
      let re = 0.0, im = 0.0;
      for (let v = 0; v < 8; v++) {
        const a = amps[mergeCut(s, sc, u, v)];
        const b = amps[mergeCut(s, sc, w, v)];
        re += a[0] * b[0] + a[1] * b[1];
        im += a[1] * b[0] - a[0] * b[1];
      }
      purity += re * re + im * im;
      const targetRe = u === w ? 0.125 : 0.0;
      const err = Math.hypot(re - targetRe, im);
      if (err > maxEntryErr) maxEntryErr = err;
    }
  }
  return { purity, maxEntryErr };
}

function applySingleQubitU(amps, q, theta, phi, lam) {
  const c = Math.cos(theta / 2.0), s = Math.sin(theta / 2.0);
  const u00 = [c, 0.0];
  const u01 = [-s * Math.cos(lam), -s * Math.sin(lam)];
  const u10 = [s * Math.cos(phi), s * Math.sin(phi)];
  const u11 = [c * Math.cos(phi + lam), c * Math.sin(phi + lam)];
  const cmul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
  const out = amps.map((v) => [v[0], v[1]]);
  const bit = 1 << q;
  for (let x = 0; x < 64; x++) {
    if ((x & bit) === 0) {
      const a0 = amps[x], a1 = amps[x | bit];
      const t00 = cmul(u00, a0), t01 = cmul(u01, a1);
      const t10 = cmul(u10, a0), t11 = cmul(u11, a1);
      out[x] = [t00[0] + t01[0], t00[1] + t01[1]];
      out[x | bit] = [t10[0] + t11[0], t10[1] + t11[1]];
    }
  }
  return out;
}

(async () => {
  let failures = 0;
  const check = (name, ok, detail) => {
    if (!ok) failures++;
    console.log(`[moonlab] ${ok ? 'PASS' : 'FAIL'}  ${name}${detail ? ' (' + detail + ')' : ''}`);
    return ok;
  };

  console.log('[moonlab] Classical 6-qubit Moonlab WASM AME(6, 2) W_5 perfect-tensor simulation (NO quantum hardware; outside Lean trust base).');

  const katStream = new CounterStream(2026);
  const first5 = Array.from({ length: 5 }, () => hex16(katStream.next()));

  const factory = require(MOONLAB_JS);
  const M = await factory({});
  const STATE_BYTES = 256;

  function newState6() {
    const p = M._malloc(STATE_BYTES);
    M.HEAPU8.fill(0, p, p + STATE_BYTES);
    const rc = M._quantum_state_init(p, 6);
    if (rc !== 0) throw new Error('quantum_state_init(6) rc=' + rc);
    return p;
  }
  const dimOf = (p) => M.HEAPU32[(p + 4) >> 2];
  const ampPtr = (p) => M.HEAPU32[(p + 8) >> 2];
  function writeAmps64(p, amps) {
    const a = ampPtr(p) >> 3;
    for (let k = 0; k < 64; k++) {
      M.HEAPF64[a + 2 * k] = amps[k][0];
      M.HEAPF64[a + 2 * k + 1] = amps[k][1];
    }
  }
  function readAmps64(p) {
    const a = ampPtr(p) >> 3;
    const out = new Array(64);
    for (let k = 0; k < 64; k++) out[k] = [M.HEAPF64[a + 2 * k], M.HEAPF64[a + 2 * k + 1]];
    return out;
  }

  const pW5 = newState6();
  check('Moonlab 6-qubit state dimension is 64', dimOf(pW5) === 64);

  writeAmps64(pW5, buildW5Amps());
  M._quantum_state_normalize(pW5);
  const w5 = readAmps64(pW5);

  const cuts = all20Cuts();
  let maxCutErr = 0.0;
  let totalPurity = 0.0;
  const cutPurities = [];
  for (const [s, sc] of cuts) {
    const { purity, maxEntryErr } = cutPurityAndMMError(w5, s, sc);
    totalPurity += purity;
    cutPurities.push({ cut: s, purity, max_entry_err: maxEntryErr });
    if (maxEntryErr > maxCutErr) maxCutErr = maxEntryErr;
  }
  check('All 20 balanced 3-qubit cuts maximally mixed (rho_S = I_8/8)', maxCutErr < TOL,
    `max entry err = ${maxCutErr.toExponential(2)}`);
  check('Total 20-cut Scott purity attains exact bound 20/8 = 2.5',
    Math.abs(totalPurity - 2.5) < TOL, `total purity = ${totalPurity.toFixed(12)}`);

  // Check all 693 weight 1..3 Pauli expectations vanish
  let pauliCount = 0;
  let maxPauli = 0.0;
  for (let a = 0; a < 64; a++) {
    for (let b = 0; b < 64; b++) {
      let wt = 0;
      for (let i = 0; i < 6; i++) if (((a >> i) & 1) || ((b >> i) & 1)) wt++;
      if (wt >= 1 && wt <= 3) {
        pauliCount++;
        let re = 0.0, im = 0.0;
        for (let x = 0; x < 64; x++) {
          let zpar = 0;
          const bx = b & x;
          for (let i = 0; i < 6; i++) zpar ^= (bx >> i) & 1;
          const sgn = zpar === 0 ? 1.0 : -1.0;
          const p0 = w5[x], p1 = w5[x ^ a];
          re += sgn * (p0[0] * p1[0] + p0[1] * p1[1]);
          im += sgn * (p0[0] * p1[1] - p0[1] * p1[0]);
        }
        const mag = Math.hypot(re, im);
        if (mag > maxPauli) maxPauli = mag;
      }
    }
  }
  check('All 693 weight 1..3 Pauli expectations vanish (pure [[6,0,4]]_2 QECC)',
    pauliCount === 693 && maxPauli < TOL, `count=${pauliCount}, max=${maxPauli.toExponential(2)}`);

  // Local SU(2)^6 invariance test (50 deterministic random local unitary orbits)
  const rng = new CounterStream(2026);
  let maxLocalUDrift = 0.0;
  for (let trial = 0; trial < N_LOCAL_UNITARIES; trial++) {
    let psi = w5;
    for (let q = 0; q < 6; q++) {
      psi = applySingleQubitU(psi, q, rng.angle(), rng.angle(), rng.angle());
    }
    writeAmps64(pW5, psi);
    M._quantum_state_normalize(pW5);
    const psiNorm = readAmps64(pW5);
    for (const [s, sc] of cuts) {
      const { purity } = cutPurityAndMMError(psiNorm, s, sc);
      const drift = Math.abs(purity - 0.125);
      if (drift > maxLocalUDrift) maxLocalUDrift = drift;
    }
  }
  check(`Local SU(2)^6 invariance across ${N_LOCAL_UNITARIES}x20 = ${N_LOCAL_UNITARIES * 20} cuts`,
    maxLocalUDrift < 1e-11, `max purity drift = ${maxLocalUDrift.toExponential(2)}`);

  // Negative tampered control: flip amplitude x=0 (analytically increases purity from 64/512 to 71/512 = 0.138671875)
  const tampered = buildW5Amps();
  tampered[0][0] = -tampered[0][0];
  writeAmps64(pW5, tampered);
  M._quantum_state_normalize(pW5);
  const tNorm = readAmps64(pW5);
  const tCut0 = cutPurityAndMMError(tNorm, cuts[0][0], cuts[0][1]);
  check('Negative tampered control breaks Scott purity lower bound strictly (71/512 > 64/512)',
    tCut0.purity > 0.13 && Math.abs(tCut0.purity - 71 / 512) < 1e-12,
    `tampered purity = ${tCut0.purity.toFixed(9)} = 71/512 > 0.125`);

  const report = {
    engine: 'moonlab-wasm-v1.2.1',
    honest_label: 'Classical 6-qubit CPU state-vector simulation (NO quantum hardware; outside Lean trust base)',
    state: 'W_5 5-wheel graph state (AME(6, 2) / [[6, 0, 4]]_2 perfect tensor)',
    qubits: 6,
    dimension: 64,
    balanced_cuts_checked: cuts.length,
    max_cut_entry_err: maxCutErr,
    total_scott_purity: totalPurity,
    low_weight_paulis_checked: pauliCount,
    max_low_weight_pauli_expect: maxPauli,
    local_unitary_trials: N_LOCAL_UNITARIES,
    max_local_unitary_purity_drift: maxLocalUDrift,
    tampered_control_purity: tCut0.purity,
    mixer_seed: 2026,
    mixer_first5: first5,
    cut_purities: cutPurities,
    all_passed: failures === 0,
  };
  fs.mkdirSync(path.dirname(OUT_JSON), { recursive: true });
  fs.writeFileSync(OUT_JSON, JSON.stringify(report, null, 2) + '\n', 'utf8');
  console.log(`[moonlab] Wrote ${OUT_JSON} (all_passed=${failures === 0})`);
  process.exit(failures === 0 ? 0 : 1);
})();
