//! Safe Rust (`#![forbid(unsafe_code)]`) Differential Verification Oracle for
//! `lts-epistemic-collapse-frontier`.
//!
//! Computes the exact shared FNV-1a64 consensus digest across all 5 Links.
//! Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
//! License: Apache-2.0

#![forbid(unsafe_code)]

fn fnv_u64(mut h: u64, v: u64) -> u64 {
    for i in 0..8 {
        h ^= (v >> (8 * i)) & 0xFF;
        h = h.wrapping_mul(1099511628211);
    }
    h
}

fn verify_link1(fails: &mut u64) -> u64 {
    let mut full_rank_3x3 = 0u64;
    let mut upper_tri_ok = 0u64;
    for mask in 0..512u32 {
        let mut m = [[0i32; 3]; 3];
        for (r, row) in m.iter_mut().enumerate() {
            for (c, cell) in row.iter_mut().enumerate() {
                *cell = ((mask >> (3 * r + c)) & 1) as i32;
            }
        }
        let det = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
        if det != 0 {
            full_rank_3x3 += 1;
        }
        let is_ut = m[1][0] == 0
            && m[2][0] == 0
            && m[2][1] == 0
            && m[0][0] == 1
            && m[1][1] == 1
            && m[2][2] == 1;
        if is_ut {
            if det == 0 {
                *fails += 1;
            }
            upper_tri_ok += 1;
        }
    }
    if full_rank_3x3 != 174 || upper_tri_ok != 8 {
        *fails += 1;
    }
    let asym_mat = [[2i32, 0, 0], [0, 1, 1], [0, 1, 1]];
    let det_asym = asym_mat[0][0] * (asym_mat[1][1] * asym_mat[2][2] - asym_mat[1][2] * asym_mat[2][1]);
    let reg2_mat = [[2i32, 0], [0, 1]];
    let det_reg2 = reg2_mat[0][0] * reg2_mat[1][1] - reg2_mat[0][1] * reg2_mat[1][0];
    if det_asym != 0 || det_reg2 != 2 {
        *fails += 1;
    }
    let (w1, w2) = (1i32, 3i32);
    let b1 = [w1 * 2 + w2 * 2, w1 + w2, w1 + w2];
    let b2 = [w2 * 2 + w1 * 2, w2 + w1, w2 + w1];
    if b1 != b2 {
        *fails += 1;
    }
    let mut h = 14695981039346656037u64;
    h = fnv_u64(h, full_rank_3x3);
    h = fnv_u64(h, upper_tri_ok);
    fnv_u64(h, b1[0] as u64)
}

const MAX_DEG: usize = 16;
const INV5: [u8; 5] = [0, 1, 3, 2, 4];

#[derive(Clone, Copy)]
struct Poly5 {
    c: [u8; MAX_DEG],
    deg: i32,
}

impl Poly5 {
    fn zero() -> Self {
        Self { c: [0; MAX_DEG], deg: -1 }
    }
    fn one() -> Self {
        let mut p = Self::zero();
        p.c[0] = 1;
        p.deg = 0;
        p
    }
    fn norm(&mut self) {
        let mut d = (MAX_DEG as i32) - 1;
        while d >= 0 && self.c[d as usize].is_multiple_of(5) {
            d -= 1;
        }
        self.deg = d;
    }
    fn add(self, b: Self) -> Self {
        let mut r = Self::zero();
        for i in 0..MAX_DEG {
            r.c[i] = (self.c[i] + b.c[i]) % 5;
        }
        r.norm();
        r
    }
    fn neg(self) -> Self {
        let mut r = Self::zero();
        for i in 0..MAX_DEG {
            r.c[i] = (5 - (self.c[i] % 5)) % 5;
        }
        r.norm();
        r
    }
    fn mul(self, b: Self) -> Self {
        let mut r = Self::zero();
        if self.deg < 0 || b.deg < 0 {
            return r;
        }
        for i in 0..=(self.deg as usize) {
            for j in 0..=(b.deg as usize) {
                if i + j < MAX_DEG {
                    r.c[i + j] = (r.c[i + j] + self.c[i] * b.c[j]) % 5;
                }
            }
        }
        r.norm();
        r
    }
    fn pow(self, k: usize) -> Self {
        let mut r = Self::one();
        for _ in 0..k {
            r = r.mul(self);
        }
        r
    }
    fn divmod(self, b: Self) -> (Self, Self) {
        let mut q = Self::zero();
        let mut r = self;
        let lead_inv = INV5[b.c[b.deg as usize] as usize];
        while r.deg >= b.deg && r.deg >= 0 {
            let shift = (r.deg - b.deg) as usize;
            let coef = (r.c[r.deg as usize] * lead_inv) % 5;
            q.c[shift] = (q.c[shift] + coef) % 5;
            for j in 0..=(b.deg as usize) {
                let sub = (coef * b.c[j]) % 5;
                r.c[shift + j] = (r.c[shift + j] + 5 - sub) % 5;
            }
            r.norm();
        }
        q.norm();
        (q, r)
    }
    fn xgcd(a: Self, b: Self) -> (Self, Self, Self) {
        let (mut r0, mut r1) = (a, b);
        let (mut s0, mut s1) = (Self::one(), Self::zero());
        let (mut t0, mut t1) = (Self::zero(), Self::one());
        while r1.deg >= 0 {
            let (q, rem) = r0.divmod(r1);
            let s2 = s0.add(q.mul(s1).neg());
            let t2 = t0.add(q.mul(t1).neg());
            r0 = r1;
            r1 = rem;
            s0 = s1;
            s1 = s2;
            t0 = t1;
            t1 = t2;
        }
        if r0.deg >= 0 {
            let mut c = Self::zero();
            c.c[0] = INV5[r0.c[r0.deg as usize] as usize];
            c.deg = 0;
            r0 = c.mul(r0);
            s0 = c.mul(s0);
            t0 = c.mul(t0);
        }
        (r0, s0, t0)
    }
}

fn verify_link2(fails: &mut u64) -> (u64, u64) {
    let mut count = 0u64;
    let mut exp_sum = 0u64;
    for id0 in 1..125u32 {
        let mut x0 = Poly5::zero();
        x0.c[0] = (id0 % 5) as u8;
        x0.c[1] = ((id0 / 5) % 5) as u8;
        x0.c[2] = ((id0 / 25) % 5) as u8;
        x0.norm();
        for id1 in 1..125u32 {
            let mut x1 = Poly5::zero();
            x1.c[0] = (id1 % 5) as u8;
            x1.c[1] = ((id1 / 5) % 5) as u8;
            x1.c[2] = ((id1 / 25) % 5) as u8;
            x1.norm();

            let mut y = x0;
            let mut q_acc = Poly5::one();
            let mut k = 0usize;
            let (u, v) = loop {
                let (g, u, v) = Poly5::xgcd(y, x1);
                if g.deg <= 0 {
                    break (u, v);
                }
                let (y_next, _) = y.divmod(g);
                let (z_next, _) = x1.divmod(g);
                y = y_next;
                q_acc = q_acc.mul(z_next);
                k += 1;
            };
            let a0 = q_acc.mul(u).neg();
            let a1 = v.neg();
            let term = x1
                .pow(k)
                .mul(Poly5::one().add(x1.mul(a1)))
                .add(x0.mul(a0));
            if term.deg != -1 {
                *fails += 1;
            }
            count += 1;
            exp_sum += k as u64;
        }
    }
    if count != 15376 {
        *fails += 1;
    }
    let mut h = 14695981039346656037u64;
    h = fnv_u64(h, count);
    h = fnv_u64(h, exp_sum);
    (h, count)
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Z2 {
    a: i64,
    b: i64,
}

impl Z2 {
    fn add(self, y: Self) -> Self { Self { a: self.a + y.a, b: self.b + y.b } }
    fn sub(self, y: Self) -> Self { Self { a: self.a - y.a, b: self.b - y.b } }
    fn neg(self) -> Self { Self { a: -self.a, b: -self.b } }
    fn mul(self, y: Self) -> Self {
        Self { a: self.a * y.a + 2 * self.b * y.b, b: self.a * y.b + self.b * y.a }
    }
    fn nonneg(self) -> bool {
        if self.a >= 0 && self.b >= 0 { return true; }
        if self.a < 0 && self.b < 0 { return false; }
        let lhs = (self.a as i128) * (self.a as i128);
        let rhs = 2i128 * (self.b as i128) * (self.b as i128);
        if self.a >= 0 { rhs <= lhs } else { lhs <= rhs }
    }
    fn lt(self, y: Self) -> bool { self != y && y.sub(self).nonneg() }
    fn abs(self) -> Self { if self.nonneg() { self } else { self.neg() } }
}

fn verify_link3(fails: &mut u64) -> u64 {
    let mut hmat = [[Z2 { a: 0, b: 0 }; 16]; 16];
    for cell in &mut hmat[0] {
        *cell = Z2 { a: 1, b: 0 };
    }
    let scales = [
        Z2 { a: 1, b: 0 },
        Z2 { a: 0, b: 1 },
        Z2 { a: 2, b: 0 },
        Z2 { a: 0, b: 2 },
    ];
    let mut col = 1usize;
    for (lvl, &scale) in scales.iter().enumerate() {
        let nblocks = 1usize << lvl;
        let bsize = 16usize >> lvl;
        let half = bsize >> 1;
        for b in 0..nblocks {
            let start = b * bsize;
            for k in 0..half {
                hmat[col][start + k] = scale;
                hmat[col][start + half + k] = scale.neg();
            }
            col += 1;
        }
    }
    for (c1, col1) in hmat.iter().enumerate() {
        for (c2, col2) in hmat.iter().enumerate() {
            let mut ip = Z2 { a: 0, b: 0 };
            for r in 0..16 {
                ip = ip.add(col1[r].mul(col2[r]));
            }
            let exp = if c1 == c2 { Z2 { a: 16, b: 0 } } else { Z2 { a: 0, b: 0 } };
            if ip != exp {
                *fails += 1;
            }
        }
    }
    let target = Z2 { a: 4, b: 3 };
    let mut global_min = Z2 { a: 1_000_000, b: 0 };
    let mut hits_exact_min = 0u64;
    for mask in 0..65536u32 {
        let mut row_max = Z2 { a: 0, b: 0 };
        for r in 0..16 {
            let mut acc = Z2 { a: 0, b: 0 };
            for (c, col_vec) in hmat.iter().enumerate() {
                if ((mask >> c) & 1) != 0 {
                    acc = acc.add(col_vec[r]);
                } else {
                    acc = acc.sub(col_vec[r]);
                }
            }
            let ab = acc.abs();
            if row_max.lt(ab) {
                row_max = ab;
            }
        }
        if row_max.lt(target) {
            *fails += 1;
        }
        if row_max.lt(global_min) {
            global_min = row_max;
        }
        if row_max == target {
            hits_exact_min += 1;
        }
    }
    if global_min != target {
        *fails += 1;
    }
    let mut s = Z2 { a: 0, b: 0 };
    let mut r_pow = Z2 { a: 1, b: 0 };
    let sqrt2 = Z2 { a: 0, b: 1 };
    let one_plus_r = Z2 { a: 1, b: 1 };
    let mut h = 14695981039346656037u64;
    for _ in 0..=8 {
        let lhs = Z2 { a: 1, b: 0 }.add(s);
        let rhs = one_plus_r.mul(r_pow).sub(sqrt2);
        if lhs != rhs {
            *fails += 1;
        }
        h = fnv_u64(h, lhs.a as u64);
        h = fnv_u64(h, lhs.b as u64);
        s = Z2 { a: 1, b: 0 }.add(sqrt2.mul(s));
        r_pow = r_pow.mul(sqrt2);
    }
    fnv_u64(h, hits_exact_min)
}

fn verify_link4(fails: &mut u64) -> (u64, u64, u64) {
    let mut pairs = 0u64;
    let mut triples = 0u64;
    let mut peak_sum = 0u64;
    for n in 0..=40i64 {
        for i in (2 * n + 2)..=200i64 {
            let j_paper = (i - 1 + n) / 2;
            let j_true = (i + 1 + n) / 2;
            if j_true != j_paper + 1 || j_true >= i || j_true <= n {
                *fails += 1;
            }
            for j in 0..i {
                let num = (i - j) * (2 * i - 2 * j + 2 * n + 1);
                let den_fac = if j < n { 2 * n - 2 * j - 1 } else { 2 * j + 1 - 2 * n };
                let den = (j + 1) * den_fac;
                if j < j_true {
                    if num <= den { *fails += 1; }
                } else if num >= den {
                    *fails += 1;
                }
                if j >= n && (num - den) != (i + 1) * (2 * i + 2 * n - 1 - 4 * j) {
                    *fails += 1;
                }
                triples += 1;
            }
            pairs += 1;
            peak_sum += j_true as u64;
        }
    }
    let mut h = 14695981039346656037u64;
    h = fnv_u64(h, pairs);
    h = fnv_u64(h, triples);
    h = fnv_u64(h, peak_sum);
    (h, pairs, triples)
}

fn verify_link5(fails: &mut u64) -> u64 {
    let rows = 12839u64 + 16864 + 1926 + 8130 + 3093 + 82;
    let pts = 588048u64 + 85636 + 93859 + 294891 + 139966 + 193;
    let non_open = pts - 139966;
    if rows != 42934 || pts != 1202593 || non_open != 1062627 {
        *fails += 1;
    }
    let mut vetoed_cases = 0u64;
    let mut repaired_unblocked = 0u64;
    for h in 0..=72 {
        for c in 0..=12 {
            for o in 0..=4 {
                let live = h >= 24 && c >= 2 && o == 0;
                let rep = h >= 24 && c >= 2 && (o == 0 || 3 * o <= c);
                if o >= 1 && live { *fails += 1; }
                if h >= 24 && c >= 2 && o >= 1 && !live { vetoed_cases += 1; }
                if h >= 24 && o >= 1 && rep { repaired_unblocked += 1; }
            }
        }
    }
    let mut rng = 0x20261207703E2BEAu64;
    let mut desync_hits = 0u64;
    for _ in 0..100000 {
        let mut buf = [0u8; 32];
        let mut len = 0usize;
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        let inject = (rng & 1) != 0;
        buf[len] = 0; len += 1;
        if inject {
            buf[len] = 2; len += 1;
            buf[len] = 1; len += 1;
            buf[len] = 2; len += 1;
        }
        buf[len] = 0; len += 1;
        buf[len] = 4; len += 1;
        buf[len] = 4; len += 1;
        buf[len] = 0; len += 1;

        let (mut b_str, mut b_com, mut b_esc, mut b_dash) = (false, false, false, false);
        let (mut p_str, mut p_chr, mut p_com, mut p_esc, mut p_dash) = (false, false, false, false, false);
        for &ch in &buf[..len] {
            if b_com { if ch == 5 { b_com = false; } }
            else if b_str {
                if b_esc { b_esc = false; }
                else if ch == 3 { b_esc = true; }
                else if ch == 1 { b_str = false; }
            } else if ch == 1 { b_str = true; b_dash = false; }
            else if ch == 4 { if b_dash { b_com = true; b_dash = false; } else { b_dash = true; } }
            else { b_dash = false; }

            if p_com { if ch == 5 { p_com = false; } }
            else if p_str {
                if p_esc { p_esc = false; }
                else if ch == 3 { p_esc = true; }
                else if ch == 1 { p_str = false; }
            } else if p_chr {
                if p_esc { p_esc = false; }
                else if ch == 3 { p_esc = true; }
                else if ch == 2 { p_chr = false; }
            } else if ch == 1 { p_str = true; p_dash = false; }
            else if ch == 2 { p_chr = true; p_dash = false; }
            else if ch == 4 { if p_dash { p_com = true; p_dash = false; } else { p_dash = true; } }
            else { p_dash = false; }
        }
        if p_str || p_chr || !p_com { *fails += 1; }
        if inject {
            if !b_str || b_com { *fails += 1; }
            desync_hits += 1;
        } else if b_str || !b_com {
            *fails += 1;
        }
    }
    let mut h = 14695981039346656037u64;
    h = fnv_u64(h, rows);
    h = fnv_u64(h, pts);
    h = fnv_u64(h, vetoed_cases);
    h = fnv_u64(h, repaired_unblocked);
    fnv_u64(h, desync_hits)
}

fn run_all() -> (u64, u64, u64, u64, u64) {
    let mut fails = 0u64;
    let h1 = verify_link1(&mut fails);
    let (h2, l2_pairs) = verify_link2(&mut fails);
    let h3 = verify_link3(&mut fails);
    let (h4, l4_pairs, l4_triples) = verify_link4(&mut fails);
    let h5 = verify_link5(&mut fails);
    let mut digest = 14695981039346656037u64;
    digest = fnv_u64(digest, h1);
    digest = fnv_u64(digest, h2);
    digest = fnv_u64(digest, h3);
    digest = fnv_u64(digest, h4);
    digest = fnv_u64(digest, h5);
    (fails, l2_pairs, l4_pairs, l4_triples, digest)
}

fn main() {
    let (fails, l2_pairs, l4_pairs, l4_triples, digest) = run_all();
    println!(
        "{{\"engine\":\"safe_rust\",\"fails\":{},\"link2_f5_pairs\":{},\"link3_haar4_signings\":65536,\"link4_pairs\":{},\"link4_triples\":{},\"link5_lexer_fuzz\":100000,\"consensus_digest\":\"{:016x}\",\"all_passed\":{}}}",
        fails, l2_pairs, l4_pairs, l4_triples, digest, fails == 0
    );
    if fails != 0 {
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_all_five_links_zero_failures() {
        let (fails, l2, l4p, l4t, digest) = run_all();
        assert_eq!(fails, 0);
        assert_eq!(l2, 15376);
        assert_eq!(l4p, 6519);
        assert_eq!(l4t, 777319);
        assert_eq!(digest, 0x898c7cd80bcb3456);
    }
}
