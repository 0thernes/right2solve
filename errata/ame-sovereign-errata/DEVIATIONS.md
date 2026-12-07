# DEVIATIONS.md — Explicit Deviations from Build Standard v1.2.0

Every deliberate deviation from Build Standard v1.2.0 is logged here honestly:

1. **No Hosted Deployment / No Service / No UI (`flags.ui = false`, `flags.service = false`, `flags.deployed = false`):**
   This repository is a formal mathematics and reproducible audit research artifact (`project_type: research`), not a web service or GUI application. Items specific to web services, containers, or UI accessibility are accurately marked `n/a` in `repo.yaml`.
2. **`lean4lean` Excluded from Active Kernel Pass Criteria:**
   As documented in `LIMITATIONS.md`, local `lean4lean` does not parse Lean 4.35.0 `module` `.olean` headers. Six compatible independent kernels (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) are enforced instead.
3. **Minimal `stack/cblas_shim/cblas.h` for Vendored QGTL on Windows:**
   Unmodified `third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c` contains `#include <cblas.h>` on line 15 without calling any CBLAS function. We supply a 10-line header shim (`stack/cblas_shim/cblas.h`) so `third_party/qgtl/` remains 100% unmodified while compiling cleanly on Windows via `zig cc`.
