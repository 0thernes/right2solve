/* SPDX-License-Identifier: Apache-2.0
 * Minimal CBLAS header shim for compiling unmodified vendored third_party/qgtl
 * differential_geometry.c (which includes <cblas.h> without calling CBLAS symbols)
 * on Windows without an external OpenBLAS installation.
 */
#ifndef LTS_EPISTEMIC_CBLAS_SHIM_H
#define LTS_EPISTEMIC_CBLAS_SHIM_H
typedef enum CBLAS_ORDER { CblasRowMajor = 101, CblasColMajor = 102 } CBLAS_ORDER;
typedef enum CBLAS_TRANSPOSE { CblasNoTrans = 111, CblasTrans = 112, CblasConjTrans = 113 } CBLAS_TRANSPOSE;
#endif
