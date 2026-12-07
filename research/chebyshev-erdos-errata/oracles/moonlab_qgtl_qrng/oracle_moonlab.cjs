"use strict";
/**
 * Independent Moonlab WASM Quantum Oracle for Erdős #142 R8/R20 Separation
 * Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
 * License: Apache-2.0
 *
 * Uses the local Moonlab quantum simulator WASM kernel to run exact Grover
 * amplitude amplification on extremal k-AP-free subsets for k = 3 and k = 4
 * at N = 3, 6, 8, 10, cross-checking every iteration against the analytical
 * Grover curve sin^2((2t+1) * arcsin(sqrt(M/2^N))) to < 1e-10.
 */
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");

const PORTFOLIO_ONLINE = "Z:\\Tools\\eshkol\\_review_20261130\\portfolio\\online";
const factory = require(path.join(PORTFOLIO_ONLINE, "moonlab.js"));

function largestAPFreeMasks(n, k) {
  let largest = 0;
  let masks = [];
  const total = 1 << n;
  for (let mask = 0; mask < total; mask++) {
    let valid = true;
    for (let d = 1; (k - 1) * d < n && valid; d++) {
      let inter = mask;
      for (let j = 1; j < k; j++) inter &= mask >> (j * d);
      if (inter) valid = false;
    }
    if (!valid) continue;
    let pc = 0;
    let tmp = mask;
    while (tmp) {
      tmp &= tmp - 1;
      pc++;
    }
    if (pc > largest) {
      largest = pc;
      masks = [];
    }
    if (pc === largest) masks.push(mask);
  }
  return { largest, masks };
}

function requireOK(res, label) {
  if (res !== 0) throw new Error(`Moonlab ${label} returned ${res}`);
}

async function main() {
  const wasmPath = path.join(PORTFOLIO_ONLINE, "moonlab.wasm");
  const wasm = fs.readFileSync(wasmPath);
  const mod = await factory({ wasmBinary: wasm, print: () => {} });

  const results = [];
  let maxErr = 0.0;

  for (const n of [3, 6, 8, 10]) {
    const dim = 1 << n;
    for (const k of [3, 4]) {
      const { largest, masks } = largestAPFreeMasks(n, k);
      const frac = masks.length / dim;
      const theta = Math.asin(Math.sqrt(frac));
      const iters = Math.max(1, Math.round(Math.PI / (4 * theta) - 0.5));

      const state = mod._malloc(256);
      requireOK(mod._quantum_state_init(state, n), "init");
      for (let q = 0; q < n; q++) requireOK(mod._gate_hadamard(state, q), "hadamard");

      const out = mod._malloc(8 * dim);
      function readMass() {
        mod._measurement_probability_distribution(state, out);
        const probs = mod.HEAPF64.slice(out / 8, out / 8 + dim);
        let marked = 0.0;
        let total = 0.0;
        for (let i = 0; i < dim; i++) total += probs[i];
        for (const idx of masks) marked += probs[idx];
        return { marked, total };
      }

      const curve = [readMass()];
      for (let r = 0; r < iters; r++) {
        for (const idx of masks) requireOK(mod._grover_oracle(state, BigInt(idx)), "oracle");
        requireOK(mod._grover_diffusion(state), "diffusion");
        curve.push(readMass());
      }

      for (let step = 0; step < curve.length; step++) {
        const pred = Math.sin((2 * step + 1) * theta) ** 2;
        const err = Math.abs(curve[step].marked - pred);
        if (err > maxErr) maxErr = err;
        if (err > 1e-10 || Math.abs(curve[step].total - 1.0) > 1e-10) {
          throw new Error(`Moonlab mismatch at n=${n}, k=${k}, step=${step}: err=${err}`);
        }
      }

      mod._free(out);
      mod._quantum_state_free(state);
      mod._free(state);

      results.push({
        n,
        k,
        dimension: dim,
        r_k_n: largest,
        num_extremal_masks: masks.length,
        grover_iterations: iters,
        initial_prob: curve[0].marked,
        final_prob: curve[curve.length - 1].marked,
      });
    }
  }

  const outJson = {
    engine: "moonlab_wasm_grover",
    wasm_sha256: crypto.createHash("sha256").update(wasm).digest("hex"),
    node_version: process.version,
    max_analytical_error: maxErr,
    results,
  };
  console.log(JSON.stringify(outJson, null, 2));
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
