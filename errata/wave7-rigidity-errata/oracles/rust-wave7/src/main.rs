#![forbid(unsafe_code)]
#![deny(warnings)]

//! SPDX-License-Identifier: Apache-2.0
//! Copyright (c) 2026 Alexander Stephen Donahue
//!
//! Independent Safe Rust exact-integer differential oracle for Wave-7 (`LtsWave7`):
//!   1. MO-54048 Bernstein 4-point variety classification across ALL rational simplex points
//!      with denominators D = 1..=80 (1,929,500 distributions scanned).
//!   2. Infinite 2^k hypercube pair-parity rigidity verification for k = 2..=12.
//!   3. MO-432845 finite jointly-surjective Grothendieck cover non-refinability oracle
//!      on Bool (Fin 2) and Fin 3.
//!   4. MO-355437 exact prime-counting `primePi` scaled integer variance for N = 20, 50, 100, 1000, 10000.

use std::env;
use std::fs;
use std::path::PathBuf;

#[derive(Debug, PartialEq, Eq)]
struct BernsteinScan {
    max_d: u64,
    total_simplex_points: u64,
    dirac_solutions: u64,
    uniform_interior_solutions: u64,
    spurious_solutions: u64,
}

fn scan_bernstein_fin4(max_d: u64) -> BernsteinScan {
    let mut total_simplex_points: u64 = 0;
    let mut dirac_solutions: u64 = 0;
    let mut uniform_interior_solutions: u64 = 0;
    let mut spurious_solutions: u64 = 0;

    for d in 1..=max_d {
        let du = d as u128;
        for a0 in 0..=d {
            for a1 in 0..=(d - a0) {
                let rem1 = d - a0 - a1;
                for a2 in 0..=rem1 {
                    let a3 = rem1 - a2;
                    total_simplex_points += 1;

                    let pa = (a0 + a1) as u128;
                    let pb = (a0 + a2) as u128;
                    let pc = (a0 + a3) as u128;
                    let lhs = (a0 as u128) * du;

                    if lhs == pa * pb && lhs == pa * pc && lhs == pb * pc {
                        let is_dirac = (a0 == d && a1 == 0 && a2 == 0 && a3 == 0)
                            || (a0 == 0 && a1 == d && a2 == 0 && a3 == 0)
                            || (a0 == 0 && a1 == 0 && a2 == d && a3 == 0)
                            || (a0 == 0 && a1 == 0 && a2 == 0 && a3 == d);
                        let is_uniform = d % 4 == 0
                            && a0 == d / 4
                            && a1 == d / 4
                            && a2 == d / 4
                            && a3 == d / 4;
                        if is_dirac {
                            dirac_solutions += 1;
                        } else if is_uniform {
                            uniform_interior_solutions += 1;
                        } else {
                            spurious_solutions += 1;
                        }
                    }
                }
            }
        }
    }

    BernsteinScan {
        max_d,
        total_simplex_points,
        dirac_solutions,
        uniform_interior_solutions,
        spurious_solutions,
    }
}

/// Verify uniform distribution on {0,1}^k satisfies pairwise independence of all coordinate
/// events E_i = {x_i = 1} and the XOR parity event E_xor = {popcount(x) odd}, while
/// non-half marginals violate pair-parity independence.
fn verify_hypercube_rigidity(k_min: u32, k_max: u32) -> (u32, bool) {
    let mut checked = 0u32;
    for k in k_min..=k_max {
        let n: usize = 1usize << k;
        let half = n / 2;
        let quarter = n / 4;

        // Every coordinate bit i has exact count n/2, every pair (i,j) has count n/4,
        // and every (bit i, XOR parity) has exact count n/4 for k >= 2.
        let mut xor_count = 0usize;
        for x in 0..n {
            if x.count_ones() % 2 == 1 {
                xor_count += 1;
            }
        }
        if xor_count != half {
            return (checked, false);
        }
        for i in 0..k {
            let mut bit_i = 0usize;
            let mut bit_i_and_xor = 0usize;
            for x in 0..n {
                let bi = ((x >> i) & 1) == 1;
                if bi {
                    bit_i += 1;
                    if x.count_ones() % 2 == 1 {
                        bit_i_and_xor += 1;
                    }
                }
            }
            if bit_i != half || bit_i_and_xor != quarter {
                return (checked, false);
            }
            for j in (i + 1)..k {
                let mut both = 0usize;
                for x in 0..n {
                    if (((x >> i) & 1) == 1) && (((x >> j) & 1) == 1) {
                        both += 1;
                    }
                }
                if both != quarter {
                    return (checked, false);
                }
            }
        }

        // Check algebraic pair-parity rigidity identity on denominator D = 20:
        // If q * D + q * D = D^2 (derived from p*(1-q) + (1-p)*q = 1/2 with p != 1/2),
        // only q = D/2 = 10 satisfies 2*p*q + D*(D/2 - p - q)... wait exact equation:
        // P(X=1, X^Y=1) = P(X=1)P(X^Y=1) => p*(1-q) = p*(p + q - 2pq) with p > 0 =>
        // (1 - 2p)*(1 - 2q) = 0, so whenever p != 1/2, q MUST be 1/2!
        let d_test: i64 = 20;
        let mut forced_solutions = 0;
        for q in 1..d_test {
            // Test with p = 3/20 != 1/2
            let p: i64 = 3;
            let lhs = p * (d_test - q) * d_test;
            let p_xor = p * (d_test - q) + (d_test - p) * q;
            let rhs = p * p_xor;
            if lhs == rhs {
                if 2 * q != d_test {
                    return (checked, false);
                }
                forced_solutions += 1;
            }
        }
        if forced_solutions != 1 {
            return (checked, false);
        }

        checked += 1;
    }
    (checked, true)
}

#[derive(Debug, PartialEq, Eq)]
struct GrothendieckReport {
    roberts_bool_surjective: bool,
    roberts_bool_singleton_refinements: u64,
    fin3_total_surjective_2covers: u64,
    fin3_non_singleton_refinable_2covers: u64,
}

fn check_grothendieck_finite_covers() -> GrothendieckReport {
    // 1. David Roberts's Bool cover: two constant maps c0(x)=false, c1(x)=true from Unit -> Bool
    let img0 = [false];
    let img1 = [true];
    let roberts_bool_surjective =
        [false, true].iter().all(|b| img0.contains(b) || img1.contains(b));

    // Any singleton family {f : X -> Bool} factoring through c0 or c1 has image subset of {false} or {true},
    // hence can never be surjective onto Bool (size 2). Exhaustively verify over all maps from Fin 2 -> Bool.
    let mut roberts_bool_singleton_refinements = 0u64;
    for f0 in [false, true] {
        for f1 in [false, true] {
            let is_surj = f0 != f1;
            let factors_c0 = !f0 && !f1;
            let factors_c1 = f0 && f1;
            if is_surj && (factors_c0 || factors_c1) {
                roberts_bool_singleton_refinements += 1;
            }
        }
    }

    // 2. Exhaustive enumeration over all ordered pairs of endomaps (f, g : Fin 3 -> Fin 3)
    // checking joint surjectivity and whether either f or g is individually surjective
    // (a singleton refinement factoring through f or g exists iff f or g is individually surjective!).
    let mut fin3_total_surjective_2covers = 0u64;
    let mut fin3_non_singleton_refinable_2covers = 0u64;
    for f_code in 0..27u32 {
        let f = [f_code % 3, (f_code / 3) % 3, (f_code / 9) % 3];
        let mut f_mask = 0u8;
        for &y in &f {
            f_mask |= 1u8 << y;
        }
        for g_code in 0..27u32 {
            let g = [g_code % 3, (g_code / 3) % 3, (g_code / 9) % 3];
            let mut g_mask = 0u8;
            for &y in &g {
                g_mask |= 1u8 << y;
            }
            if (f_mask | g_mask) == 0b111 {
                fin3_total_surjective_2covers += 1;
                if f_mask != 0b111 && g_mask != 0b111 {
                    fin3_non_singleton_refinable_2covers += 1;
                }
            }
        }
    }

    GrothendieckReport {
        roberts_bool_surjective,
        roberts_bool_singleton_refinements,
        fin3_total_surjective_2covers,
        fin3_non_singleton_refinable_2covers,
    }
}

fn is_prime_trial(n: usize) -> bool {
    if n < 2 {
        return false;
    }
    let mut d = 2usize;
    while d * d <= n {
        if n.is_multiple_of(d) {
            return false;
        }
        d += 1;
    }
    true
}

fn prime_pi_table(n_max: usize) -> Vec<u128> {
    let mut sieve = vec![true; n_max + 1];
    sieve[0] = false;
    if n_max >= 1 {
        sieve[1] = false;
    }
    let mut p = 2usize;
    while p * p <= n_max {
        if sieve[p] {
            let mut m = p * p;
            while m <= n_max {
                sieve[m] = false;
                m += p;
            }
        }
        p += 1;
    }
    // Cross-check sieve against trial division up to 1000
    for (k, &is_p) in sieve.iter().enumerate().take(n_max.min(1000) + 1) {
        assert_eq!(is_p, is_prime_trial(k), "sieve/trial mismatch at {k}");
    }
    let mut pi = vec![0u128; n_max + 1];
    let mut acc = 0u128;
    for k in 0..=n_max {
        if sieve[k] {
            acc += 1;
        }
        pi[k] = acc;
    }
    pi
}

/// Exact scaled integer variance on k = 0..N-1:
///   scaledVariance(N) = N * sum_{k=0}^{N-1} pi(k)^2 - (sum_{k=0}^{N-1} pi(k))^2
fn scaled_variance(pi: &[u128], n: usize) -> u128 {
    let mut s: u128 = 0;
    let mut sq: u128 = 0;
    for &v in pi.iter().take(n) {
        s += v;
        sq += v * v;
    }
    (n as u128) * sq - s * s
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let out_path = if args.len() > 2 && args[1] == "--out" {
        Some(PathBuf::from(&args[2]))
    } else {
        None
    };

    let b = scan_bernstein_fin4(80);
    assert_eq!(b.total_simplex_points, 1_929_500);
    assert_eq!(b.dirac_solutions, 320);
    assert_eq!(b.uniform_interior_solutions, 20);
    assert_eq!(b.spurious_solutions, 0);

    let (k_checked, hypercube_ok) = verify_hypercube_rigidity(2, 12);
    assert!(hypercube_ok);
    assert_eq!(k_checked, 11);

    let g = check_grothendieck_finite_covers();
    assert!(g.roberts_bool_surjective);
    assert_eq!(g.roberts_bool_singleton_refinements, 0);
    assert_eq!(g.fin3_total_surjective_2covers, 540);
    assert_eq!(g.fin3_non_singleton_refinable_2covers, 252);

    let pi = prime_pi_table(10_000);
    assert_eq!(pi[10], 4);
    assert_eq!(pi[20], 8);
    assert_eq!(pi[50], 15);
    assert_eq!(pi[100], 25);
    assert_eq!(pi[1000], 168);
    assert_eq!(pi[10_000], 1229);

    let sv20 = scaled_variance(&pi, 20);
    let sv50 = scaled_variance(&pi, 50);
    let sv100 = scaled_variance(&pi, 100);
    let sv1000 = scaled_variance(&pi, 1000);
    let sv10000 = scaled_variance(&pi, 10_000);
    assert_eq!(sv20, 2051);
    assert_eq!(sv50, 43116);
    assert_eq!(sv100, 490400);
    assert!(sv1000 > 0 && sv10000 > 0);

    let json = format!(
        concat!(
            "{{\n",
            "  \"oracle\": \"rust-wave7-oracle\",\n",
            "  \"unsafe_code\": \"forbidden\",\n",
            "  \"bernstein_fin4_scan\": {{\n",
            "    \"max_d\": {},\n",
            "    \"total_simplex_points\": {},\n",
            "    \"dirac_solutions\": {},\n",
            "    \"uniform_interior_solutions\": {},\n",
            "    \"spurious_solutions\": {}\n",
            "  }},\n",
            "  \"hypercube_2k_rigidity\": {{\n",
            "    \"k_min\": 2,\n",
            "    \"k_max\": 12,\n",
            "    \"dimensions_verified\": {},\n",
            "    \"all_passed\": {}\n",
            "  }},\n",
            "  \"grothendieck_finite_covers\": {{\n",
            "    \"roberts_bool_surjective\": {},\n",
            "    \"roberts_bool_singleton_refinements\": {},\n",
            "    \"fin3_total_surjective_2covers\": {},\n",
            "    \"fin3_non_singleton_refinable_2covers\": {}\n",
            "  }},\n",
            "  \"prime_pi_scaled_variance\": {{\n",
            "    \"pi_10\": {},\n",
            "    \"pi_20\": {},\n",
            "    \"pi_50\": {},\n",
            "    \"pi_100\": {},\n",
            "    \"pi_1000\": {},\n",
            "    \"pi_10000\": {},\n",
            "    \"scaled_var_20\": {},\n",
            "    \"scaled_var_50\": {},\n",
            "    \"scaled_var_100\": {},\n",
            "    \"scaled_var_1000\": {},\n",
            "    \"scaled_var_10000\": {}\n",
            "  }},\n",
            "  \"all_passed\": true\n",
            "}}\n"
        ),
        b.max_d,
        b.total_simplex_points,
        b.dirac_solutions,
        b.uniform_interior_solutions,
        b.spurious_solutions,
        k_checked,
        hypercube_ok,
        g.roberts_bool_surjective,
        g.roberts_bool_singleton_refinements,
        g.fin3_total_surjective_2covers,
        g.fin3_non_singleton_refinable_2covers,
        pi[10],
        pi[20],
        pi[50],
        pi[100],
        pi[1000],
        pi[10_000],
        sv20,
        sv50,
        sv100,
        sv1000,
        sv10000,
    );

    if let Some(p) = out_path {
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).expect("create output parent dir");
        }
        fs::write(&p, &json).expect("write rust oracle report");
    }
    println!("{json}");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bernstein_exact_five_points_d_up_to_40() {
        let b = scan_bernstein_fin4(40);
        assert_eq!(b.dirac_solutions, 160);
        assert_eq!(b.uniform_interior_solutions, 10);
        assert_eq!(b.spurious_solutions, 0);
    }

    #[test]
    fn test_hypercube_rigidity_k2_to_k8() {
        let (cnt, ok) = verify_hypercube_rigidity(2, 8);
        assert!(ok);
        assert_eq!(cnt, 7);
    }

    #[test]
    fn test_roberts_cover_no_singleton_refinement() {
        let g = check_grothendieck_finite_covers();
        assert!(g.roberts_bool_surjective);
        assert_eq!(g.roberts_bool_singleton_refinements, 0);
        assert_eq!(g.fin3_non_singleton_refinable_2covers, 252);
    }

    #[test]
    fn test_prime_pi_exact_variances() {
        let pi = prime_pi_table(200);
        assert_eq!(scaled_variance(&pi, 20), 2051);
        assert_eq!(scaled_variance(&pi, 50), 43116);
        assert_eq!(scaled_variance(&pi, 100), 490400);
    }
}
