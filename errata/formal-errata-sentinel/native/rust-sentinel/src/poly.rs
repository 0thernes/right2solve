#![forbid(unsafe_code)]
//! Exact `Q[x]` polynomials and exact Cauchy-Sturm-Hermite-Biehler classification
//! of the root half-plane triad `(n_rhp, n_imag, n_lhp)` for the block-Laplacian
//! matrix `M(A) = [[B - A, -A], [A - B, D]]` of a strongly connected simple digraph.

use crate::bigint::{BigInt, BigRat};

/// Polynomial in ascending powers: `coeffs[k]` is the coefficient of `x^k`.
/// Invariant: trailing zeros are stripped (`coeffs.last()` is non-zero).
#[derive(Clone)]
pub struct Poly {
    pub coeffs: Vec<BigRat>,
}

impl Poly {
    pub fn zero() -> Self {
        Self { coeffs: Vec::new() }
    }

    pub fn from_coeffs(mut coeffs: Vec<BigRat>) -> Self {
        while coeffs.last().map_or(false, |c| c.is_zero()) {
            coeffs.pop();
        }
        Self { coeffs }
    }

    pub fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }

    pub fn deg(&self) -> usize {
        if self.coeffs.is_empty() { 0 } else { self.coeffs.len() - 1 }
    }

    pub fn lc(&self) -> &BigRat {
        self.coeffs.last().expect("lc of zero poly")
    }

    pub fn neg(&self) -> Self {
        Self { coeffs: self.coeffs.iter().map(|c| c.neg_val()).collect() }
    }

    pub fn make_monic(&self) -> Self {
        if self.is_zero() {
            return Self::zero();
        }
        let inv_lc = self.lc().clone();
        Self::from_coeffs(self.coeffs.iter().map(|c| c.div(&inv_lc)).collect())
    }

    /// Normalize to primitive integer polynomial (preserving leading sign!).
    /// Prevents rational denominator blowup during Sturm remainder chains.
    pub fn make_primitive_preserve_sign(&self) -> Self {
        if self.is_zero() {
            return Self::zero();
        }
        // Multiply through by LCM of denominators (or product, then divide by GCD of numerators)
        let mut common_den = BigInt::one();
        for c in &self.coeffs {
            if !c.is_zero() {
                let g = BigInt::gcd(&common_den, &c.den);
                common_den = common_den.div_exact(&g).mul(&c.den);
            }
        }
        let mut ints: Vec<BigInt> = self
            .coeffs
            .iter()
            .map(|c| {
                if c.is_zero() {
                    BigInt::zero()
                } else {
                    c.num.mul(&common_den.div_exact(&c.den))
                }
            })
            .collect();
        let mut content = BigInt::zero();
        for v in &ints {
            if !v.is_zero() {
                content = BigInt::gcd(&content, v);
            }
        }
        if !content.is_zero() && !(content.limbs.len() == 1 && content.limbs[0] == 1) {
            for v in &mut ints {
                if !v.is_zero() {
                    *v = v.div_exact(&content);
                }
            }
        }
        Self::from_coeffs(
            ints.into_iter()
                .map(|n| BigRat { num: n, den: BigInt::one() })
                .collect(),
        )
    }

    pub fn derivative(&self) -> Self {
        if self.coeffs.len() <= 1 {
            return Self::zero();
        }
        let mut out = Vec::with_capacity(self.coeffs.len() - 1);
        for (k, c) in self.coeffs.iter().enumerate().skip(1) {
            out.push(c.mul(&BigRat::from_i128(k as i128)));
        }
        Self::from_coeffs(out)
    }

    pub fn div_rem(&self, divisor: &Self) -> (Self, Self) {
        assert!(!divisor.is_zero(), "Poly division by zero");
        if self.is_zero() || self.deg() < divisor.deg() {
            return (Self::zero(), self.clone());
        }
        let mut rem = self.coeffs.clone();
        let d_deg = divisor.deg();
        let d_lc = divisor.lc().clone();
        let mut q = vec![BigRat::zero(); self.deg() - d_deg + 1];
        for i in (d_deg..=self.deg()).rev() {
            let coef = rem[i].div(&d_lc);
            q[i - d_deg] = coef.clone();
            if !coef.is_zero() {
                for j in 0..=d_deg {
                    let sub = coef.mul(&divisor.coeffs[j]);
                    rem[i - d_deg + j] = rem[i - d_deg + j].sub(&sub);
                }
            }
        }
        (Self::from_coeffs(q), Self::from_coeffs(rem))
    }

    pub fn gcd(a: &Self, b: &Self) -> Self {
        let mut x = a.make_primitive_preserve_sign();
        let mut y = b.make_primitive_preserve_sign();
        while !y.is_zero() {
            let (_, r) = x.div_rem(&y);
            x = y;
            y = r.make_primitive_preserve_sign();
        }
        x.make_monic()
    }

    pub fn sign_at_pos_inf(&self) -> i32 {
        if self.is_zero() { 0 } else { self.lc().signum() }
    }

    pub fn sign_at_neg_inf(&self) -> i32 {
        if self.is_zero() {
            return 0;
        }
        let s = self.lc().signum();
        if self.deg() % 2 == 0 { s } else { -s }
    }
}

fn sign_variations(signs: &[i32]) -> i32 {
    let mut prev = 0i32;
    let mut v = 0i32;
    for &s in signs {
        if s == 0 {
            continue;
        }
        if prev != 0 && s != prev {
            v += 1;
        }
        prev = s;
    }
    v
}

/// Exact Cauchy index `I_{-∞}^{+∞}(f1 / f0)` where `deg(f0) > deg(f1)` and `gcd(f0, f1) = 1`.
/// Uses exact sign-preserving primitive Sturm remainder sequence `f_{k+1} = -rem(f_{k-1}, f_k)`.
fn cauchy_index_inf(f0: &Poly, f1: &Poly) -> i32 {
    if f1.is_zero() {
        return 0;
    }
    let mut seq = vec![
        f0.make_primitive_preserve_sign(),
        f1.make_primitive_preserve_sign(),
    ];
    loop {
        let n = seq.len();
        let (_, r) = seq[n - 2].div_rem(&seq[n - 1]);
        if r.is_zero() {
            break;
        }
        seq.push(r.neg().make_primitive_preserve_sign());
    }
    let s_neg: Vec<i32> = seq.iter().map(|p| p.sign_at_neg_inf()).collect();
    let s_pos: Vec<i32> = seq.iter().map(|p| p.sign_at_pos_inf()).collect();
    sign_variations(&s_neg) - sign_variations(&s_pos)
}

/// Exact count of ALL real roots of polynomial `p` (counted with multiplicity!).
/// Uses Yun/recursive square-free factorization + exact Sturm theorem on `(-∞, +∞)`.
pub fn count_real_roots_with_mult(p: &Poly) -> usize {
    if p.is_zero() || p.deg() == 0 {
        return 0;
    }
    let dp = p.derivative();
    let g = Poly::gcd(p, &dp);
    let (sqf, rem) = p.div_rem(&g);
    assert!(rem.is_zero());
    // Sturm count of distinct real roots of `sqf` on (-∞, +∞) equals Cauchy index of `sqf' / sqf`!
    let sqf_d = sqf.derivative();
    let distinct = cauchy_index_inf(&sqf, &sqf_d);
    assert!(distinct >= 0, "Sturm root count must be non-negative");
    (distinct as usize) + count_real_roots_with_mult(&g)
}

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub struct SpectralTriad {
    pub mult_zero: usize,
    pub n_rhp: usize,  // Re(λ) > 0
    pub n_imag: usize, // Re(λ) = 0, λ ≠ 0
    pub n_lhp: usize,  // Re(λ) < 0 (strictly unstable!)
}

/// Exact Faddeev-LeVerrier characteristic polynomial `det(λI - M)` for `m × m` integer matrix `M`.
/// Returns coefficients `c[0..=m]` in ascending powers of `λ` (`c[m] = 1`).
pub fn charpoly_faddeev(m: usize, mat: &[i128]) -> Vec<i128> {
    let mut b = vec![0i128; m * m];
    let mut next_b = vec![0i128; m * m];
    let mut c_desc = vec![0i128; m + 1]; // c_desc[k] = coeff of λ^{m-k}
    c_desc[0] = 1;

    // k = 1: B_1 = M, c_1 = -tr(M)
    b.copy_from_slice(mat);
    let mut tr1 = 0i128;
    for i in 0..m {
        tr1 += b[i * m + i];
    }
    c_desc[1] = -tr1;

    for k in 2..=m {
        // S = B_{k-1} + c_{k-1} * I
        for i in 0..m {
            b[i * m + i] += c_desc[k - 1];
        }
        // B_k = M * S
        for i in 0..m {
            for j in 0..m {
                let mut acc = 0i128;
                for t in 0..m {
                    acc = acc
                        .checked_add(
                            mat[i * m + t]
                                .checked_mul(b[t * m + j])
                                .expect("Faddeev i128 mul overflow"),
                        )
                        .expect("Faddeev i128 add overflow");
                }
                next_b[i * m + j] = acc;
            }
        }
        std::mem::swap(&mut b, &mut next_b);
        let mut tr = 0i128;
        for i in 0..m {
            tr += b[i * m + i];
        }
        assert_eq!(tr % (k as i128), 0, "Faddeev trace must divide cleanly by k");
        c_desc[k] = -tr / (k as i128);
    }

    // Reverse to ascending powers: c[j] = coeff of λ^j
    let mut c_asc = vec![0i128; m + 1];
    for k in 0..=m {
        c_asc[m - k] = c_desc[k];
    }
    c_asc
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Fast-path exact checked-`i128` Routh-Hurwitz positivity test for `R(s) = ∑_{k=0}^d p[k] s^k`
/// (`p[d] > 0`, `p[0] ≠ 0`). Returns `Some(true)` ONLY when mathematically guaranteed that
/// ALL `d` roots have strictly `Re(s) < 0` (`Re(λ) > 0`). Returns `None` if ANY Routh
/// leading coefficient is `<= 0` OR checked `i128` arithmetic overflows (triggering exact BigRat).
fn fast_strictly_hurwitz_i128(r_asc: &[i128]) -> Option<bool> {
    let d = r_asc.len() - 1;
    if d == 0 {
        return Some(true);
    }
    // Necessary condition: every coefficient of R(s) must be strictly positive!
    for &c in r_asc {
        if c <= 0 {
            return None;
        }
    }
    if d <= 2 {
        return Some(true);
    }
    // Build initial two Routh rows from highest degree downward:
    // row0 = [p[d], p[d-2], p[d-4], ...]
    // row1 = [p[d-1], p[d-3], p[d-5], ...]
    let cols = d / 2 + 1;
    let mut row0 = vec![0i128; cols];
    let mut row1 = vec![0i128; cols];
    let mut idx = 0;
    let mut k = d as isize;
    while k >= 0 {
        row0[idx] = r_asc[k as usize];
        if k >= 1 {
            row1[idx] = r_asc[(k - 1) as usize];
        }
        idx += 1;
        k -= 2;
    }
    for _step in 2..=d {
        if row1[0] <= 0 {
            return None;
        }
        let mut next = vec![0i128; cols];
        let a = row0[0];
        let b = row1[0];
        let mut row_gcd = 0i128;
        for j in 0..(cols - 1) {
            // next[j] = b * row0[j+1] - a * row1[j+1] (same sign as Routh entry since b > 0!)
            let t1 = b.checked_mul(row0[j + 1])?;
            let t2 = a.checked_mul(row1[j + 1])?;
            let val = t1.checked_sub(t2)?;
            next[j] = val;
            if val != 0 {
                row_gcd = gcd_i128(row_gcd, val);
            }
        }
        if next[0] <= 0 {
            return None;
        }
        if row_gcd > 1 {
            for v in &mut next {
                *v /= row_gcd;
            }
        }
        row0 = row1;
        row1 = next;
    }
    if row1[0] > 0 { Some(true) } else { None }
}

/// 100% Exact Cauchy-Sturm-Hermite-Biehler classifier for `P(λ) = ∑ c_asc[k] λ^k`.
/// Never uses floating point; handles repeated roots, imaginary-axis roots, and singular Routh rows.
pub fn classify_charpoly_exact(c_asc: &[i128], use_fast_path: bool) -> SpectralTriad {
    let mut mult_zero = 0usize;
    while mult_zero < c_asc.len() && c_asc[mult_zero] == 0 {
        mult_zero += 1;
    }
    let q = &c_asc[mult_zero..];
    let d = q.len() - 1;
    if d == 0 {
        return SpectralTriad { mult_zero, n_rhp: 0, n_imag: 0, n_lhp: 0 };
    }
    // R(s) = (-1)^d Q(-s) = ∑_{k=0}^d r[k] s^k with r[d] = q[d] = 1 > 0
    // Note: roots of R(s) are s = -λ, so:
    //   Re(s) < 0  <=>  Re(λ) > 0 (n_rhp)
    //   Re(s) = 0  <=>  Re(λ) = 0 (n_imag)
    //   Re(s) > 0  <=>  Re(λ) < 0 (n_lhp, strictly unstable!)
    let mut r_asc = vec![0i128; d + 1];
    for k in 0..=d {
        let sign = if (d - k) % 2 == 0 { 1i128 } else { -1i128 };
        r_asc[k] = sign * q[k];
    }
    assert!(r_asc[d] > 0);

    if use_fast_path && fast_strictly_hurwitz_i128(&r_asc) == Some(true) {
        return SpectralTriad { mult_zero, n_rhp: d, n_imag: 0, n_lhp: 0 };
    }

    // Exact BigRat Cauchy-Sturm decomposition:
    // R(i y) = U(y) + i V(y), where:
    //   U(y) = ∑_{m} (-1)^m r[2m] y^{2m}
    //   V(y) = ∑_{m} (-1)^m r[2m+1] y^{2m+1}
    let mut u_coeffs = vec![BigRat::zero(); d + 1];
    let mut v_coeffs = vec![BigRat::zero(); d + 1];
    for k in 0..=d {
        let m = k / 2;
        let sgn = if m % 2 == 0 { 1i128 } else { -1i128 };
        let val = BigRat::from_i128(sgn * r_asc[k]);
        if k % 2 == 0 {
            u_coeffs[k] = val;
        } else {
            v_coeffs[k] = val;
        }
    }
    let u = Poly::from_coeffs(u_coeffs);
    let v = Poly::from_coeffs(v_coeffs);

    let g = Poly::gcd(&u, &v);
    let deg_g = g.deg();
    let (u0, rem_u) = u.div_rem(&g);
    let (v0, rem_v) = v.div_rem(&g);
    assert!(rem_u.is_zero() && rem_v.is_zero());

    // Roots of g(y): real roots correspond to pure imaginary s = i y (Re = 0);
    // non-real conjugate pairs of g(y) come in symmetric pairs ±Re(s) ≠ 0, split 50/50!
    let n_imag = count_real_roots_with_mult(&g);
    assert!(deg_g >= n_imag && (deg_g - n_imag) % 2 == 0);
    let sym_pairs = (deg_g - n_imag) / 2;

    // Coprime residual R0(s) of degree d0 = d - deg_g has ZERO imaginary-axis roots:
    let d0 = d - deg_g;
    let (n_rhp_0, n_lhp_0) = if d0 == 0 {
        (0, 0)
    } else {
        // Sign-normalized Cauchy index:
        // If d0 is even: deg(U0) = d0 > deg(V0), n_L - n_R = -I(V0 / U0)
        // If d0 is odd:  deg(V0) = d0 > deg(U0), n_L - n_R = +I(U0 / V0)
        let diff: i32 = if d0 % 2 == 0 {
            assert_eq!(u0.deg(), d0);
            -cauchy_index_inf(&u0, &v0)
        } else {
            assert_eq!(v0.deg(), d0);
            cauchy_index_inf(&v0, &u0)
        };
        let d0_i = d0 as i32;
        assert!((d0_i + diff) % 2 == 0 && d0_i + diff >= 0 && d0_i - diff >= 0);
        let n_l = ((d0_i + diff) / 2) as usize; // Re(s) < 0 <=> Re(λ) > 0
        let n_r = ((d0_i - diff) / 2) as usize; // Re(s) > 0 <=> Re(λ) < 0
        (n_l, n_r)
    };

    let triad = SpectralTriad {
        mult_zero,
        n_rhp: n_rhp_0 + sym_pairs,
        n_imag,
        n_lhp: n_lhp_0 + sym_pairs,
    };
    assert_eq!(triad.n_rhp + triad.n_imag + triad.n_lhp, d);
    triad
}
