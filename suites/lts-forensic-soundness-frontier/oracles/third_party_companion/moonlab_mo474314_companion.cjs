// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Moonlab Classical WASM State-Vector Companion (strictly outside Lean 4 trust base).
// Executes vendored MIT-licensed `third_party/moonlab/moonlab.js` + `moonlab.wasm` under Node.
// Uses a 3-qubit register (2^3 = 8 basis states indexing all subsets of the explicit
// 3-vertex cut S = {inl 0, inl 1, inl 2} of graphG in mo-474314) to verify classical
// uniform-subset (H^{\otimes 3}) and GHZ-correlated (CNOT_{1,2} CNOT_{0,1} H_0) norm/probability conservation.
// Zero quantum hardware or quantum-advantage claims.

const fs = require("fs");
const path = require("path");
const crypto = require("crypto");

async function main() {
  const repoRoot = path.resolve(__dirname, "..", "..");
  const moonlabDir = path.join(repoRoot, "third_party", "moonlab");
  const wasmPath = path.join(moonlabDir, "moonlab.wasm");
  const jsPath = path.join(moonlabDir, "moonlab.js");
  const wasmSha256 = crypto.createHash("sha256").update(fs.readFileSync(wasmPath)).digest("hex");

  const createMoonlab = require(jsPath);
  const mod = await createMoonlab({
    locateFile: (f) => path.join(moonlabDir, f),
  });

  // Allocate struct quantum_state_t (generous 256-byte buffer in WASM heap)
  const stPtr = mod._malloc(256);
  const rcInit = mod._quantum_state_init(stPtr, 3);
  if (rcInit !== 0) {
    throw new Error(`quantum_state_init failed with rc=${rcInit}`);
  }

  // 1. Uniform superposition over all 2^3 = 8 subsets of cut S = {inl 0, inl 1, inl 2}
  mod._gate_hadamard(stPtr, 0);
  mod._gate_hadamard(stPtr, 1);
  mod._gate_hadamard(stPtr, 2);
  let uniformSum = 0.0;
  let uniformMaxErr = 0.0;
  for (let mask = 0; mask < 8; mask++) {
    const p = mod._quantum_state_get_probability(stPtr, BigInt(mask));
    uniformSum += p;
    uniformMaxErr = Math.max(uniformMaxErr, Math.abs(p - 0.125));
  }
  mod._quantum_state_free(stPtr);

  // 2. 3-qubit GHZ state across cut vertices (inl 0, inl 1, inl 2)
  const rcInit2 = mod._quantum_state_init(stPtr, 3);
  if (rcInit2 !== 0) {
    throw new Error(`quantum_state_init #2 failed with rc=${rcInit2}`);
  }
  mod._gate_hadamard(stPtr, 0);
  mod._gate_cnot(stPtr, 0, 1);
  mod._gate_cnot(stPtr, 1, 2);
  const p000 = mod._quantum_state_get_probability(stPtr, 0n);
  const p111 = mod._quantum_state_get_probability(stPtr, 7n);
  let ghzOffDiagMax = 0.0;
  for (let mask = 1; mask < 7; mask++) {
    ghzOffDiagMax = Math.max(ghzOffDiagMax, mod._quantum_state_get_probability(stPtr, BigInt(mask)));
  }
  mod._quantum_state_free(stPtr);
  mod._free(stPtr);

  const uniformOk = Math.abs(uniformSum - 1.0) < 1e-12 && uniformMaxErr < 1e-12;
  const ghzOk = Math.abs(p000 - 0.5) < 1e-12 && Math.abs(p111 - 0.5) < 1e-12 && ghzOffDiagMax < 1e-12;
  const allPassed = uniformOk && ghzOk;

  const out = {
    companion: "moonlab-wasm-classical-statevector-outside-lean",
    library: "third_party/moonlab (MIT, classical WASM CPU simulator under Node)",
    node_version: process.version,
    moonlab_wasm_sha256: wasmSha256,
    cut3_qubits: 3,
    uniform_subset_prob_sum: Number(uniformSum.toFixed(12)),
    uniform_max_err: uniformMaxErr,
    ghz_p000: Number(p000.toFixed(12)),
    ghz_p111: Number(p111.toFixed(12)),
    ghz_offdiag_max: ghzOffDiagMax,
    all_passed: allPassed,
  };
  console.log(JSON.stringify(out, null, 2));
  process.exit(allPassed ? 0 : 1);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
