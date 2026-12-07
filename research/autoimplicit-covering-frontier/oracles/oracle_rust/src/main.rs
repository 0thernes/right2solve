// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Safe Rust Oracle (#![forbid(unsafe_code)])

#![forbid(unsafe_code)]

const FNV_OFFSET: u64 = 14695981039346656037;
const FNV_PRIME: u64 = 1099511628211;

fn fnv_u64(mut h: u64, v: u64) -> u64 {
    for s in (0..64).step_by(8) {
        h ^= (v >> s) & 0xFF;
        h = h.wrapping_mul(FNV_PRIME);
    }
    h
}

fn is_prime(n: u32) -> bool {
    if n < 2 {
        return false;
    }
    let mut d = 2u32;
    while d * d <= n {
        if n % d == 0 {
            return false;
        }
        d += 1;
    }
    true
}

fn isqrt_u64(mut n: u64) -> u64 {
    let mut x = 0u64;
    let mut bit = 1u64 << 30;
    while bit > n {
        bit >>= 2;
    }
    while bit != 0 {
        if n >= x + bit {
            n -= x + bit;
            x = (x >> 1) + bit;
        } else {
            x >>= 1;
        }
        bit >>= 2;
    }
    x
}

fn build_w(ps: &[u32], m: usize) -> (Vec<u8>, u32) {
    let mut w = vec![0u8; m];
    let mut sum = 0u32;
    for u in 0..m {
        let mut c = 0u32;
        for &p in ps {
            if (u as u32) % p == 0 {
                c += 1;
            }
        }
        let v = if c >= 2 { 2 } else { c as u8 };
        w[u] = v;
        sum += v as u32;
    }
    (w, sum)
}

fn sliding_max(w: &[u8], m: usize, r: usize) -> u32 {
    if r == 0 {
        return 0;
    }
    let mut cur = 0u32;
    for i in 0..r {
        cur += w[i % m] as u32;
    }
    let mut best = cur;
    for u in 1..m {
        cur = cur - (w[u - 1] as u32) + (w[(u + r - 1) % m] as u32);
        if cur > best {
            best = cur;
        }
    }
    best
}

const STRASSEN_U: [[i8; 4]; 7] = [
    [1, 0, 0, 1], [0, 0, 1, 1], [1, 0, 0, 0], [0, 0, 0, 1],
    [1, 1, 0, 0], [-1, 0, 1, 0], [0, 1, 0, -1],
];
const STRASSEN_V: [[i8; 4]; 7] = [
    [1, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, -1], [-1, 0, 1, 0],
    [0, 0, 0, 1], [1, 1, 0, 0], [0, 0, 1, 1],
];
const STRASSEN_W: [[i8; 7]; 4] = [
    [1, 0, 0, 1, -1, 0, 1],
    [0, 0, 1, 0, 1, 0, 0],
    [0, 1, 0, 1, 0, 0, 0],
    [1, -1, 1, 0, 0, 1, 0],
];

const LADERMAN_U: [[i8; 9]; 23] = [
    [1, 1, 1, -1, -1, 0, 0, -1, -1], [1, 0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0],
    [-1, 0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0],
    [-1, 0, 0, 0, 0, 0, 1, 1, 0], [-1, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0],
    [1, 1, 1, 0, -1, -1, -1, -1, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, -1, 0, 0, 0, 0, 1, 1],
    [0, 0, 1, 0, 0, 0, 0, 0, -1], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 1],
    [0, 0, -1, 0, 1, 1, 0, 0, 0], [0, 0, 1, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1],
];
const LADERMAN_V: [[i8; 9]; 23] = [
    [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, -1, 0, 0, 1, 0, 0, 0, 0], [-1, 1, 0, 1, -1, -1, -1, 0, 1],
    [1, -1, 0, 0, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, -1, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, -1, 0, 0, 0], [-1, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 0], [-1, 0, 1, 1, -1, -1, -1, 1, 0], [0, 0, 0, 0, 1, 0, 1, -1, 0],
    [0, 0, 0, 0, 1, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, -1, 1, 0],
    [0, 0, 0, 0, 0, 1, 1, 0, -1], [0, 0, 0, 0, 0, 1, 0, 0, -1], [0, 0, 0, 0, 0, 0, -1, 0, 1],
    [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1],
];
const LADERMAN_W: [[i8; 23]; 9] = [
    [0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0],
    [1,0,0,1,1,1,0,0,0,0,0,1,0,1,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,1,0,1,1,0,0,0,1,0,1,0,1,0,0,0,0,0],
    [0,1,1,1,0,1,0,0,0,0,0,0,0,1,0,1,1,0,0,0,0,0,0],
    [0,1,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,1,0,0,1,0,0],
    [0,0,0,0,0,1,1,1,0,0,1,1,1,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,0,1,0],
    [0,0,0,0,0,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
];

fn main() {
    let mut h = FNV_OFFSET;
    let primes: Vec<u32> = (2..=500).filter(|&p| is_prime(p)).collect();

    let (w3, e3) = build_w(&[2, 3, 5], 30);
    let (w4, e4) = build_w(&[2, 3, 5, 7], 210);
    let (w5, e5) = build_w(&[2, 3, 5, 7, 11], 2310);
    let (w6, e6) = build_w(&[2, 3, 5, 7, 11, 13], 30030);

    let ww3 = (30 / 2 + 30 / 3 + 30 / 5) - e3;
    let ww4 = (210 / 2 + 210 / 3 + 210 / 5 + 210 / 7) - e4;
    let ww5 = (2310 / 2 + 2310 / 3 + 2310 / 5 + 2310 / 7 + 2310 / 11) - e5;
    let ww6 = (30030 / 2 + 30030 / 3 + 30030 / 5 + 30030 / 7 + 30030 / 11 + 30030 / 13) - e6;

    for v in [e3, ww3, e4, ww4, e5, ww5, e6, ww6] {
        h = fnv_u64(h, v as u64);
    }

    for n in 1u32..=500 {
        let mut bare = 0u32;
        let mut rem3 = 0u32;
        let mut rem4 = 0u32;
        let mut rem5 = 0u32;
        let mut rem6 = 0u32;
        for &p in &primes {
            if p > n {
                break;
            }
            let c = (n + p - 1) / p;
            bare += c;
            if p > 5 { rem3 += c; }
            if p > 7 { rem4 += c; }
            if p > 11 { rem5 += c; }
            if p > 13 { rem6 += c; }
        }
        let ub3 = if n >= 5 { (n / 30) * e3 + sliding_max(&w3, 30, (n % 30) as usize) + rem3 } else { bare };
        let ub4 = if n >= 7 { (n / 210) * e4 + sliding_max(&w4, 210, (n % 210) as usize) + rem4 } else { bare };
        let ub5 = if n >= 11 { (n / 2310) * e5 + sliding_max(&w5, 2310, (n % 2310) as usize) + rem5 } else { bare };
        h = fnv_u64(h, n as u64);
        h = fnv_u64(h, bare as u64);
        h = fnv_u64(h, ub3 as u64);
        h = fnv_u64(h, ub4 as u64);
        h = fnv_u64(h, ub5 as u64);
        if n <= 320 {
            let ub6 = if n >= 13 { sliding_max(&w6, 30030, n as usize) + rem6 } else { bare };
            h = fnv_u64(h, ub6 as u64);
        }
    }

    const NMAX: usize = 100000;
    let mut is_s2 = vec![0u8; NMAX + 1];
    let lim = isqrt_u64(NMAX as u64) as usize;
    for x in 0..=lim {
        let x2 = x * x;
        for y in x..=lim {
            let s = x2 + y * y;
            if s > NMAX {
                break;
            }
            is_s2[s] = 1;
        }
    }
    let s2_count: u64 = is_s2.iter().map(|&v| v as u64).sum();
    let mut records: Vec<(u64, u64, u64)> = Vec::new();
    let mut prev = 0usize;
    let mut max_gap = 0usize;
    for n in 1..=NMAX {
        if is_s2[n] != 0 {
            let g = n - prev;
            if g > max_gap {
                max_gap = g;
                records.push((prev as u64, n as u64, g as u64));
            }
            prev = n;
        }
    }
    let mut bc_ok = 1u64;
    for n in 0..=(NMAX as u64) {
        let x = isqrt_u64(n);
        let y = isqrt_u64(n - x * x) + 1;
        let m = x * x + y * y;
        let d = m - n - 1;
        let d2 = d * d;
        if !(m > n && d2 * d2 <= 64 * n) {
            bc_ok = 0;
            break;
        }
    }
    h = fnv_u64(h, s2_count);
    h = fnv_u64(h, records.len() as u64);
    h = fnv_u64(h, bc_ok);
    for (a, b, g) in &records {
        h = fnv_u64(h, *a);
        h = fnv_u64(h, *b);
        h = fnv_u64(h, *g);
    }

    let mut smis = 0u64;
    let mut lmis = 0u64;
    for e in 0..4 {
        let (r, c) = (e / 2, e % 2);
        for i in 0..4 {
            let (ia, ka) = (i / 2, i % 2);
            for j in 0..4 {
                let (kb, jb) = (j / 2, j % 2);
                let expv: i64 = if ia == r && jb == c && ka == kb { 1 } else { 0 };
                let mut got: i64 = 0;
                for m in 0..7 {
                    got += (STRASSEN_W[e][m] as i64) * (STRASSEN_U[m][i] as i64) * (STRASSEN_V[m][j] as i64);
                }
                if got != expv { smis += 1; }
                h = fnv_u64(h, got as u64);
            }
        }
    }
    for e in 0..9 {
        let (r, c) = (e / 3, e % 3);
        for i in 0..9 {
            let (ia, ka) = (i / 3, i % 3);
            for j in 0..9 {
                let (kb, jb) = (j / 3, j % 3);
                let expv: i64 = if ia == r && jb == c && ka == kb { 1 } else { 0 };
                let mut got: i64 = 0;
                for m in 0..23 {
                    got += (LADERMAN_W[e][m] as i64) * (LADERMAN_U[m][i] as i64) * (LADERMAN_V[m][j] as i64);
                }
                if got != expv { lmis += 1; }
                h = fnv_u64(h, got as u64);
            }
        }
    }
    h = fnv_u64(h, smis);
    h = fnv_u64(h, lmis);

    println!(
        "{{\"engine\":\"rust_safe\",\"digest_fnv1a64\":\"{:016x}\",\"s2_count\":{},\"records\":{},\"strassen_mismatches\":{},\"laderman_mismatches\":{}}}",
        h, s2_count, records.len(), smis, lmis
    );
    assert_eq!(smis, 0);
    assert_eq!(lmis, 0);
    assert_eq!(bc_ok, 1);
}
