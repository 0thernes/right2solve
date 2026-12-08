#![forbid(unsafe_code)]
//! Independent safe-Rust verification oracle for `lts-forensic-errata-frontier`.
//!
//! Computes from scratch (zero external crates, zero shared code with Lean/Python):
//! 1. E9 (`mo-137989`): Franel-4 harmonic obstruction `W_4(p) mod p` for ALL primes `p <= 5000`,
//!    identifying every accidental vanishing prime where `A_{p-1}^{(3)} == 1 (mod p^3)`.
//! 2. E3 (`mo-298064`): Exact rank-1 & rank-2 symmetric matrix trace census over F_p for `m = 2`
//!    (`p <= 43`) and `m = 3, t = 1` (`p <= 13`).
//! 3. E1 (`mo-107437`): Directed cycle `C_n` Routh-Hurwitz & spectral min-Re(lambda) across `n = 2..=1000`.
//! 4. E2 (`mo-217457`): Exact `i128` GCD-reduced rational recurrence & determinants for `W_LTS`, `W_1`, `W_2`.
//! 5. E5 (`wiki.lefttosolve.com`): Exact mod-3 vacuity check across all 9 `euler_mersenne` quadratics.
//! 6. E13 (`oeis-a357127`): Exhaustive Bouras OEIS A357127 verification across `2 <= n <= 5000`
//!    (Conjecture 1, Conjecture 2 sum identity, and exact `gcd / p | (p^2 + 3)` obstruction census).

use std::collections::BTreeMap;
use std::env;
use std::fs::File;
use std::io::Write;

fn is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 || n == 3 {
        return true;
    }
    if n.is_multiple_of(2) || n.is_multiple_of(3) {
        return false;
    }
    let mut d = 5u64;
    while d * d <= n {
        if n.is_multiple_of(d) || n.is_multiple_of(d + 2) {
            return false;
        }
        d += 6;
    }
    true
}

fn mod_pow(mut base: u64, mut exp: u64, m: u64) -> u64 {
    let mut res = 1u64;
    base %= m;
    while exp > 0 {
        if exp & 1 == 1 {
            res = ((res as u128 * base as u128) % m as u128) as u64;
        }
        base = ((base as u128 * base as u128) % m as u128) as u64;
        exp >>= 1;
    }
    res
}

/// Computes `W_4(p) mod p = sum_{s=1}^{p-1} s^{-2} * sum_{k=0}^s C(s, k)^4 (mod p)` in O(p^2) time
/// using exact modular Pascal row recurrence and modular inverses.
fn compute_w4_mod_p(p: u64) -> u64 {
    let pm = p as usize;
    let mut row = vec![0u64; pm];
    row[0] = 1;
    let mut total: u128 = 0;
    for s in 1..pm {
        // Update row to binomials C(s, k) mod p in-place from right to left
        for k in (1..=s).rev() {
            let v = row[k] + row[k - 1];
            row[k] = if v >= p { v - p } else { v };
        }
        let mut f4: u128 = 0;
        for &c in &row[0..=s] {
            let c2 = (c as u128 * c as u128) % p as u128;
            let c4 = (c2 * c2) % p as u128;
            f4 += c4;
            if f4 >= p as u128 {
                f4 -= p as u128;
            }
        }
        let inv = mod_pow(s as u64, p - 2, p) as u128;
        let inv2 = (inv * inv) % p as u128;
        total = (total + inv2 * f4) % p as u128;
    }
    total as u64
}

fn count_sym2_ranks(p: u64, a: u64) -> (u64, u64) {
    let mut r1 = 0u64;
    let mut r2 = 0u64;
    for x in 0..p {
        let d2 = (a + p - x) % p;
        for y in 0..p {
            let det_zero = (x * d2) % p == (y * y) % p;
            let is_zero = x == 0 && y == 0 && a.is_multiple_of(p);
            if det_zero {
                if !is_zero {
                    r1 += 1;
                }
            } else {
                r2 += 1;
            }
        }
    }
    (r1, r2)
}

fn count_sym3_rank1(p: u64, a: u64) -> u64 {
    let mut count = 0u64;
    for d0 in 0..p {
        for d1 in 0..p {
            let d2 = (a + 2 * p - d0 - d1) % p;
            for e01 in 0..p {
                if (d0 * d1) % p != (e01 * e01) % p {
                    continue;
                }
                for e02 in 0..p {
                    if (d0 * d2) % p != (e02 * e02) % p {
                        continue;
                    }
                    for e12 in 0..p {
                        if d0 == 0 && d1 == 0 && d2 == 0 && e01 == 0 && e02 == 0 && e12 == 0 {
                            continue;
                        }
                        if (d1 * d2) % p == (e12 * e12) % p
                            && (d0 * e12) % p == (e01 * e02) % p
                            && (d1 * e02) % p == (e01 * e12) % p
                            && (d2 * e01) % p == (e02 * e12) % p
                        {
                            count += 1;
                        }
                    }
                }
            }
        }
    }
    count
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Rat {
    num: i128,
    den: i128,
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

impl Rat {
    fn new(num: i128, den: i128) -> Self {
        assert!(den != 0);
        let (n, d) = if den < 0 { (-num, -den) } else { (num, den) };
        let g = gcd_i128(n, d);
        Rat { num: n / g, den: d / g }
    }
    fn zero() -> Self {
        Rat { num: 0, den: 1 }
    }
    fn one() -> Self {
        Rat { num: 1, den: 1 }
    }
    fn add(self, o: Self) -> Self {
        Rat::new(self.num * o.den + o.num * self.den, self.den * o.den)
    }
    fn sub(self, o: Self) -> Self {
        Rat::new(self.num * o.den - o.num * self.den, self.den * o.den)
    }
    fn mul(self, o: Self) -> Self {
        Rat::new(self.num * o.num, self.den * o.den)
    }
    fn div(self, o: Self) -> Self {
        Rat::new(self.num * o.den, self.den * o.num)
    }
    fn neg(self) -> Self {
        Rat { num: -self.num, den: self.den }
    }
    fn lt(self, o: Self) -> bool {
        self.num * o.den < o.num * self.den
    }
    fn to_str(self) -> String {
        if self.den == 1 {
            format!("{}", self.num)
        } else {
            format!("{}/{}", self.num, self.den)
        }
    }
}

fn eval_mo217457(w: [Rat; 8], steps: usize) -> (Vec<Rat>, Vec<Rat>) {
    // Index bitmask: x*4 + y*2 + z
    let marg_a = |k: usize| -> Rat {
        match k {
            0 => w[0].add(w[1]).add(w[2]).add(w[3]),
            1 => w[4].add(w[5]).add(w[6]).add(w[7]),
            _ => Rat::zero(),
        }
    };
    let marg_b = |k: usize| -> Rat {
        match k {
            0 => w[0].add(w[1]).add(w[4]).add(w[5]),
            1 => w[2].add(w[3]).add(w[6]).add(w[7]),
            _ => Rat::zero(),
        }
    };
    let marg_c = |k: usize| -> Rat {
        match k {
            0 => w[0].add(w[2]).add(w[4]).add(w[6]),
            1 => w[1].add(w[3]).add(w[5]).add(w[7]),
            _ => Rat::zero(),
        }
    };
    let s = |k: usize| -> Rat {
        match k {
            0 => w[0],
            1 => w[1].add(w[2]).add(w[4]),
            2 => w[3].add(w[5]).add(w[6]),
            3 => w[7],
            _ => Rat::zero(),
        }
    };
    let run_seq = |force: &dyn Fn(usize) -> Rat, u0: Rat, u1: Rat, u2: Rat| -> Vec<Rat> {
        let mut u = vec![u0, u1, u2];
        for n in 0..(steps - 2) {
            let mut conv = Rat::zero();
            for k in 0..(n + 2) {
                conv = conv.add(s(k + 1).mul(u[n + 2 - k]));
            }
            let val = u[n].add(force(n + 3)).sub(conv).div(s(0));
            u.push(val);
        }
        u
    };
    let al = run_seq(
        &|n| marg_a(n - 2).neg(),
        Rat::one(),
        Rat::zero(),
        Rat::one().neg().div(marg_b(0).mul(marg_c(0))),
    );
    let be = run_seq(
        &|n| {
            let mut conv = Rat::zero();
            for k in 0..n {
                conv = conv.add(marg_a(k).mul(marg_b(n - 1 - k)));
            }
            marg_a(n - 2).neg().mul(marg_c(0)).add(marg_c(0).mul(conv))
        },
        Rat::zero(),
        Rat::one(),
        marg_c(1).neg().div(marg_c(0)).sub(Rat::one().div(marg_b(0))),
    );
    let mut d1 = Vec::new();
    let mut d2 = Vec::new();
    for n in 0..(steps - 1) {
        d1.push(al[n].mul(be[n + 1]).sub(be[n].mul(al[n + 1])));
    }
    for n in 0..(steps - 2) {
        d2.push(al[n].mul(be[n + 2]).sub(be[n].mul(al[n + 2])));
    }
    (d1, d2)
}

/// Complex quadratic root solver for `z^2 + (p1 + i q1) z + (p2 + i q2) = 0`,
/// returning the minimum real part among the two roots.
fn min_re_quad(p1: f64, q1: f64, p2: f64, q2: f64) -> f64 {
    // Discriminant D = (p1 + i q1)^2 - 4(p2 + i q2) = dr + i di
    let dr = p1 * p1 - q1 * q1 - 4.0 * p2;
    let di = 2.0 * p1 * q1 - 4.0 * q2;
    let r = (dr * dr + di * di).sqrt();
    let sr = ((r + dr) * 0.5).max(0.0).sqrt();
    let re1 = 0.5 * (-p1 + sr);
    let re2 = 0.5 * (-p1 - sr);
    re1.min(re2)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let max_prime: u64 = args
        .iter()
        .position(|a| a == "--max-prime")
        .and_then(|i| args.get(i + 1))
        .and_then(|s| s.parse().ok())
        .unwrap_or(5000);
    let out_path: Option<String> = args
        .iter()
        .position(|a| a == "--out")
        .and_then(|i| args.get(i + 1))
        .cloned();

    // 1. E9: W_4(p) mod p across all primes <= max_prime
    let mut w4_entries: Vec<(u64, u64)> = Vec::new();
    let mut vanishing_primes: Vec<u64> = Vec::new();
    for p in 2..=max_prime {
        if is_prime(p) {
            let w = compute_w4_mod_p(p);
            w4_entries.push((p, w));
            if w == 0 {
                vanishing_primes.push(p);
            }
        }
    }

    // 2. E3: Exact finite field symmetric trace-rank census
    let mut sym2_ok = true;
    let mut sym2_checked = 0u64;
    for p in 2..=43 {
        if !is_prime(p) {
            continue;
        }
        let (r1_0, r2_0) = count_sym2_ranks(p, 0);
        let (r1_1, r2_1) = count_sym2_ranks(p, 1);
        let holds = if p == 2 {
            r1_0 == 1 && r1_1 == 2 && r2_0 == 2 && r2_1 == 2
        } else if p % 4 == 3 {
            r1_0 == 0 && r1_1 == p + 1 && r2_0 == p * p - 1 && r2_1 == p * p - p - 1
        } else {
            r1_0 == 2 * (p - 1)
                && r1_1 == p - 1
                && r2_0 == (p - 1) * (p - 1)
                && r2_1 == p * p - p + 1
        };
        if !holds {
            sym2_ok = false;
        }
        sym2_checked += 1;
    }
    let mut sym3_table: Vec<(u64, u64, u64)> = Vec::new();
    for &p in &[2u64, 3, 5, 7, 11, 13] {
        let s0 = count_sym3_rank1(p, 0);
        let s1 = count_sym3_rank1(p, 1);
        assert_eq!(s0, p * p - 1);
        assert_eq!(s1, p * p);
        sym3_table.push((p, s0, s1));
    }

    // 3. E1: Directed cycle C_n spectral dichotomy for n = 2..=1000
    let mut c_n_min_re: Vec<(usize, f64, f64)> = Vec::new();
    let mut all_ge5_strict_lhp = true;
    for n in 2..=1000usize {
        let mut worst_re = f64::INFINITY;
        let mut worst_h = f64::INFINITY;
        for k in 1..n {
            let theta = 2.0 * std::f64::consts::PI * (k as f64) / (n as f64);
            let c = theta.cos();
            let s = theta.sin();
            let p1 = c - 2.0;
            let q1 = s;
            let p2 = 2.0 * c * (c - 1.0);
            let q2 = 2.0 * s * (c - 1.0);
            let h = -2.0 * c * (1.0 - c) * (2.0 * (c - 1.0) * (c - 1.0) + 1.0);
            let re = min_re_quad(p1, q1, p2, q2);
            if re < worst_re {
                worst_re = re;
            }
            if h < worst_h {
                worst_h = h;
            }
        }
        if n >= 5 && !(worst_re < -1e-12 && worst_h < -1e-12) {
            all_ge5_strict_lhp = false;
        }
        if n <= 12 {
            c_n_min_re.push((n, worst_re, worst_h));
        }
    }

    // 4. E2: Exact rational determinants for mo-217457
    let w_lts = [
        Rat::new(1, 2), Rat::zero(), Rat::zero(), Rat::zero(),
        Rat::new(1, 2), Rat::zero(), Rat::zero(), Rat::zero(),
    ];
    let w_com = [
        Rat::new(1, 2), Rat::zero(), Rat::zero(), Rat::zero(),
        Rat::zero(), Rat::zero(), Rat::zero(), Rat::new(1, 2),
    ];
    let w_full = [
        Rat::new(7, 16), Rat::new(1, 48), Rat::new(1, 48), Rat::new(1, 48),
        Rat::new(1, 48), Rat::new(1, 48), Rat::new(1, 48), Rat::new(7, 16),
    ];
    let (d1_lts, _) = eval_mo217457(w_lts, 5);
    let (d1_com, d2_com) = eval_mo217457(w_com, 6);
    let (d1_full, d2_full) = eval_mo217457(w_full, 6);
    assert_eq!(d1_lts[0], d1_lts[1]);
    assert!(d1_com[3].lt(d1_com[2]) && d2_com[0].lt(d2_com[1]));
    assert!(d1_full[3].lt(d1_full[2]) && d2_full[0].lt(d2_full[1]));

    // 5. E5: All 9 wiki euler_mersenne mod-3 vacuity ring check
    let ring_ms: [u64; 9] = [1, 3, 4, 5, 6, 7, 8, 9, 11];
    let mut ring_ok = true;
    for &m in &ring_ms {
        let forbidden = if m % 3 == 0 { 1 } else { 2 };
        for n in 0..10_000u64 {
            let val = 2 * n * n + (8 * m + 2) * n + (4 * m - 1);
            if val % 3 == forbidden || val % 4 != 3 {
                ring_ok = false;
            }
        }
    }
    assert!(ring_ok && sym2_ok && all_ge5_strict_lhp);

    // 6. E13 (`oeis-a357127`): Bouras OEIS A357127 exhaustive check for 2 <= n <= 5000
    fn gpf_u64(mut x: u64) -> u64 {
        let mut best = 1u64;
        while x.is_multiple_of(2) {
            best = 2;
            x /= 2;
        }
        let mut d = 3u64;
        while d * d <= x {
            while x.is_multiple_of(d) {
                best = d;
                x /= d;
            }
            d += 2;
        }
        if x > 1 {
            best = x;
        }
        best
    }
    fn a357127_u64(n: u64) -> u64 {
        let p = gpf_u64(n - 1).max(gpf_u64(n * n + n + 1));
        if p > n { p } else { 1 }
    }
    fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
        while b != 0 {
            let t = a % b;
            a = b;
            b = t;
        }
        a
    }
    let mut bouras_nontrivial: u64 = 0;
    let mut bouras_conj1_fails: u64 = 0;
    let mut bouras_conj2_pairs: u64 = 0;
    let mut bouras_conj2_sum_fails: u64 = 0;
    let mut bouras_gcd_refutations: u64 = 0;
    let mut bouras_obstruction_law_ok = true;
    let mut by_val: BTreeMap<u64, u64> = BTreeMap::new();
    for n in 2u64..=5000 {
        let v = a357127_u64(n);
        if v != 1 {
            bouras_nontrivial += 1;
            let m = v - n - 1;
            if a357127_u64(m) != v {
                bouras_conj1_fails += 1;
            }
            if let Some(&prev) = by_val.get(&v) {
                bouras_conj2_pairs += 1;
                if prev + n + 1 != v {
                    bouras_conj2_sum_fails += 1;
                }
                let g = gcd_u64(prev * prev + prev + 1, n * n + n + 1);
                if g != v {
                    bouras_gcd_refutations += 1;
                    let extra = g / v;
                    if !g.is_multiple_of(v)
                        || !(v * v + 3).is_multiple_of(extra)
                        || extra.is_multiple_of(3)
                    {
                        bouras_obstruction_law_ok = false;
                    }
                }
            } else {
                by_val.insert(v, n);
            }
        }
    }
    assert!(
        bouras_conj1_fails == 0 && bouras_conj2_sum_fails == 0 && bouras_obstruction_law_ok
    );

    // 9. E15: Ordowski OEIS A298076 positive-base forward verification & cyclotomic refutations
    // Scan composite n in {4, 6, 8, 9, 10, 12} and positive bases 2 <= b <= 150 where (b^n-1)/(b-1) fits in u128.
    let mut ordowski_fwd_fails = 0u64;
    let mut ordowski_rev_refutations: Vec<(u64, u64)> = Vec::new();
    let composite_ns: [u64; 6] = [4, 6, 8, 9, 10, 12];
    let prime_divs_of = |n: u64| -> Vec<u64> {
        let mut out = Vec::new();
        let mut x = n;
        let mut d = 2u64;
        while d * d <= x {
            if x.is_multiple_of(d) {
                out.push(d);
                while x.is_multiple_of(d) {
                    x /= d;
                }
            }
            d += 1;
        }
        if x > 1 {
            out.push(x);
        }
        out
    };
    let geom_sum_u128 = |b: u64, n: u64| -> u128 {
        let mut acc = 0u128;
        let b128 = b as u128;
        for _ in 0..n {
            acc = acc * b128 + 1;
        }
        acc
    };
    let small_prime_factors_u128 = |mut x: u128| -> Vec<u128> {
        let mut fs = Vec::new();
        let mut d = 2u128;
        while d * d <= x && d <= 200_000 {
            if x.is_multiple_of(d) {
                fs.push(d);
                while x.is_multiple_of(d) {
                    x /= d;
                }
            }
            d += if d == 2 { 1 } else { 2 };
        }
        if x > 1 {
            fs.push(x);
        }
        fs
    };
    for &n in &composite_ns {
        let pdivs = prime_divs_of(n);
        for b in 2u64..=150 {
            let bn_mod_n = mod_pow(b, n, n);
            let weak_fermat = bn_mod_n == (b % n);
            let mut rhs_primes_ok = weak_fermat;
            if rhs_primes_ok {
                for &p in &pdivs {
                    let vp = geom_sum_u128(b, p);
                    for q in small_prime_factors_u128(vp) {
                        if q % (n as u128) != 1 {
                            rhs_primes_ok = false;
                            break;
                        }
                    }
                    if !rhs_primes_ok {
                        break;
                    }
                }
            }
            let vn = geom_sum_u128(b, n);
            // Check forward direction: if vn % n == 1, verify weak Fermat holds universally
            if vn % (n as u128) == 1 && !weak_fermat {
                ordowski_fwd_fails += 1;
            }
            // Check reverse direction for pairs passing RHS
            if rhs_primes_ok {
                let mut has_bad_div = false;
                for q in small_prime_factors_u128(vn) {
                    if q % (n as u128) != 1 {
                        has_bad_div = true;
                        break;
                    }
                }
                if has_bad_div {
                    ordowski_rev_refutations.push((b, n));
                }
            }
        }
    }
    assert!(ordowski_fwd_fails == 0);
    assert!(ordowski_rev_refutations.contains(&(12, 12)));
    assert!(ordowski_rev_refutations.contains(&(72, 8)));

    // Format compact deterministic JSON
    let mut json = String::new();
    json.push_str("{\n");
    json.push_str("  \"oracle\": \"rust-auditor-1.0.0\",\n");
    json.push_str(&format!("  \"max_prime\": {},\n", max_prime));
    json.push_str(&format!("  \"primes_scanned\": {},\n", w4_entries.len()));
    json.push_str(&format!(
        "  \"w4_vanishing_primes\": [{}],\n",
        vanishing_primes
            .iter()
            .map(|p| p.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    ));
    json.push_str("  \"w4_small_primes\": {\n");
    let small: Vec<String> = w4_entries
        .iter()
        .take(15)
        .map(|(p, w)| format!("    \"{}\": {}", p, w))
        .collect();
    json.push_str(&small.join(",\n"));
    json.push_str("\n  },\n");
    json.push_str(&format!("  \"sym2_primes_verified\": {},\n", sym2_checked));
    json.push_str(&format!("  \"sym2_all_ok\": {},\n", sym2_ok));
    json.push_str(&format!(
        "  \"sym3_rank1_table\": [{}],\n",
        sym3_table
            .iter()
            .map(|(p, s0, s1)| format!("[{}, {}, {}]", p, s0, s1))
            .collect::<Vec<_>>()
            .join(", ")
    ));
    json.push_str(&format!(
        "  \"digraph_c_n_all_ge5_strict_lhp_up_to_1000\": {},\n",
        all_ge5_strict_lhp
    ));
    json.push_str("  \"digraph_c_n_sample\": [\n");
    let cn_lines: Vec<String> = c_n_min_re
        .iter()
        .map(|(n, re, h)| format!("    {{\"n\": {}, \"min_re\": {:.12}, \"min_H\": {:.12}}}", n, re, h))
        .collect();
    json.push_str(&cn_lines.join(",\n"));
    json.push_str("\n  ],\n");
    json.push_str(&format!(
        "  \"mo217457_comonotonic_D1\": [{}],\n",
        d1_com.iter().map(|r| format!("\"{}\"", r.to_str())).collect::<Vec<_>>().join(", ")
    ));
    json.push_str(&format!(
        "  \"mo217457_comonotonic_D2\": [{}],\n",
        d2_com.iter().map(|r| format!("\"{}\"", r.to_str())).collect::<Vec<_>>().join(", ")
    ));
    json.push_str(&format!(
        "  \"mo217457_full_support_D1\": [{}],\n",
        d1_full.iter().map(|r| format!("\"{}\"", r.to_str())).collect::<Vec<_>>().join(", ")
    ));
    json.push_str(&format!(
        "  \"mo217457_full_support_D2\": [{}],\n",
        d2_full.iter().map(|r| format!("\"{}\"", r.to_str())).collect::<Vec<_>>().join(", ")
    ));
    json.push_str(&format!("  \"mod3_ring_9_all_ok\": {},\n", ring_ok));
    json.push_str(&format!(
        "  \"bouras_a357127_5000\": {{\"nontrivial\": {}, \"conj1_fails\": {}, \"conj2_pairs\": {}, \"conj2_sum_fails\": {}, \"gcd_refutations\": {}, \"obstruction_law_ok\": {}}},\n",
        bouras_nontrivial,
        bouras_conj1_fails,
        bouras_conj2_pairs,
        bouras_conj2_sum_fails,
        bouras_gcd_refutations,
        bouras_obstruction_law_ok
    ));
    json.push_str(&format!(
        "  \"ordowski_a298076_pos_base\": {{\"fwd_fails\": {}, \"rev_refutations_count\": {}, \"rev_refutations\": [{}]}},\n",
        ordowski_fwd_fails,
        ordowski_rev_refutations.len(),
        ordowski_rev_refutations
            .iter()
            .map(|(b, n)| format!("[{}, {}]", b, n))
            .collect::<Vec<_>>()
            .join(", ")
    ));
    json.push_str("  \"w4_all\": [\n");
    let all_lines: Vec<String> = w4_entries
        .iter()
        .map(|(p, w)| format!("    [{}, {}]", p, w))
        .collect();
    json.push_str(&all_lines.join(",\n"));
    json.push_str("\n  ]\n}\n");

    if let Some(path) = out_path {
        let mut f = File::create(&path).expect("failed to create output JSON");
        f.write_all(json.as_bytes()).expect("failed to write output JSON");
        eprintln!(
            "Wrote {} ({} primes scanned; W4(p)==0 mod p at {:?})",
            path,
            w4_entries.len(),
            vanishing_primes
        );
    } else {
        print!("{}", json);
    }
}
