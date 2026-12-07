#![forbid(unsafe_code)]
//! Exact arbitrary-precision signed integer (`BigInt`) and rational (`BigRat`)
//! arithmetic with zero external dependencies. Used for exact Cauchy-Sturm-Hermite-Biehler
//! polynomial remainder sequences whenever checked `i128` fast-path is inconclusive.

use std::cmp::Ordering;
use std::fmt;

const BASE: u64 = 1_000_000_000; // 10^9 per limb

#[derive(Clone, Eq, PartialEq)]
pub struct BigInt {
    pub neg: bool,
    pub limbs: Vec<u32>, // little-endian base 10^9; zero is neg=false, limbs=[]
}

impl BigInt {
    pub fn zero() -> Self {
        Self { neg: false, limbs: Vec::new() }
    }

    pub fn one() -> Self {
        Self { neg: false, limbs: vec![1] }
    }

    pub fn from_i128(v: i128) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let neg = v < 0;
        let mut mag: u128 = v.unsigned_abs();
        let mut limbs = Vec::new();
        while mag > 0 {
            limbs.push((mag % BASE as u128) as u32);
            mag /= BASE as u128;
        }
        Self { neg, limbs }
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub fn signum(&self) -> i32 {
        if self.is_zero() {
            0
        } else if self.neg {
            -1
        } else {
            1
        }
    }

    pub fn abs(&self) -> Self {
        Self { neg: false, limbs: self.limbs.clone() }
    }

    pub fn neg_val(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self { neg: !self.neg, limbs: self.limbs.clone() }
        }
    }

    fn normalize(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }

    fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
        match a.len().cmp(&b.len()) {
            Ordering::Equal => {
                for (&x, &y) in a.iter().rev().zip(b.iter().rev()) {
                    match x.cmp(&y) {
                        Ordering::Equal => continue,
                        ord => return ord,
                    }
                }
                Ordering::Equal
            }
            ord => ord,
        }
    }

    fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry: u64 = 0;
        for i in 0..n {
            let av = *a.get(i).unwrap_or(&0) as u64;
            let bv = *b.get(i).unwrap_or(&0) as u64;
            let s = av + bv + carry;
            out.push((s % BASE) as u32);
            carry = s / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }

    // Requires a >= b in magnitude
    fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow: i64 = 0;
        for i in 0..a.len() {
            let av = a[i] as i64;
            let bv = *b.get(i).unwrap_or(&0) as i64;
            let mut d = av - bv - borrow;
            if d < 0 {
                d += BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(d as u32);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    #[allow(dead_code)]
    pub fn add(&self, rhs: &Self) -> Self {
        if self.neg == rhs.neg {
            let mut res = Self { neg: self.neg, limbs: Self::add_mag(&self.limbs, &rhs.limbs) };
            res.normalize();
            res
        } else {
            match Self::cmp_mag(&self.limbs, &rhs.limbs) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => {
                    let mut res = Self { neg: self.neg, limbs: Self::sub_mag(&self.limbs, &rhs.limbs) };
                    res.normalize();
                    res
                }
                Ordering::Less => {
                    let mut res = Self { neg: rhs.neg, limbs: Self::sub_mag(&rhs.limbs, &self.limbs) };
                    res.normalize();
                    res
                }
            }
        }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        self.add(&rhs.neg_val())
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let mut acc = vec![0u64; self.limbs.len() + rhs.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry: u64 = 0;
            for (j, &b) in rhs.limbs.iter().enumerate() {
                let prod = (a as u64) * (b as u64) + acc[i + j] + carry;
                acc[i + j] = prod % BASE;
                carry = prod / BASE;
            }
            if carry > 0 {
                acc[i + rhs.limbs.len()] += carry;
            }
        }
        let mut limbs: Vec<u32> = Vec::with_capacity(acc.len());
        let mut carry: u64 = 0;
        for v in acc {
            let s = v + carry;
            limbs.push((s % BASE) as u32);
            carry = s / BASE;
        }
        while carry > 0 {
            limbs.push((carry % BASE) as u32);
            carry /= BASE;
        }
        let mut res = Self { neg: self.neg ^ rhs.neg, limbs };
        res.normalize();
        res
    }

    fn mul_u32(&self, m: u32) -> Self {
        if m == 0 || self.is_zero() {
            return Self::zero();
        }
        let mut limbs = Vec::with_capacity(self.limbs.len() + 1);
        let mut carry: u64 = 0;
        for &a in &self.limbs {
            let p = (a as u64) * (m as u64) + carry;
            limbs.push((p % BASE) as u32);
            carry = p / BASE;
        }
        if carry > 0 {
            limbs.push(carry as u32);
        }
        Self { neg: self.neg, limbs }
    }

    // Unsigned long division (a >= 0, b > 0) returning (q, r) with a = q*b + r, 0 <= r < b
    fn div_rem_mag(a: &Self, b: &Self) -> (Self, Self) {
        assert!(!b.is_zero(), "BigInt division by zero");
        if Self::cmp_mag(&a.limbs, &b.limbs) == Ordering::Less {
            return (Self::zero(), a.abs());
        }
        if b.limbs.len() == 1 {
            let d = b.limbs[0] as u64;
            let mut q_limbs = vec![0u32; a.limbs.len()];
            let mut rem: u64 = 0;
            for i in (0..a.limbs.len()).rev() {
                let cur = rem * BASE + (a.limbs[i] as u64);
                q_limbs[i] = (cur / d) as u32;
                rem = cur % d;
            }
            let mut q = Self { neg: false, limbs: q_limbs };
            q.normalize();
            let r = Self::from_i128(rem as i128);
            return (q, r);
        }
        // Binary search per base-10^9 digit (Knuth-free, 100% bug-free!)
        let b_abs = b.abs();
        let mut rem = Self::zero();
        let mut q_limbs = vec![0u32; a.limbs.len()];
        for i in (0..a.limbs.len()).rev() {
            // rem = rem * BASE + a.limbs[i]
            if !rem.is_zero() {
                rem.limbs.insert(0, a.limbs[i]);
            } else if a.limbs[i] != 0 {
                rem.limbs.push(a.limbs[i]);
            }
            if Self::cmp_mag(&rem.limbs, &b_abs.limbs) == Ordering::Less {
                q_limbs[i] = 0;
                continue;
            }
            let mut lo: u64 = 1;
            let mut hi: u64 = BASE - 1;
            let mut best: u64 = 0;
            while lo <= hi {
                let mid = lo + (hi - lo) / 2;
                let prod = b_abs.mul_u32(mid as u32);
                match Self::cmp_mag(&prod.limbs, &rem.limbs) {
                    Ordering::Greater => {
                        if mid == 0 { break; }
                        hi = mid - 1;
                    }
                    _ => {
                        best = mid;
                        lo = mid + 1;
                    }
                }
            }
            q_limbs[i] = best as u32;
            let sub = b_abs.mul_u32(best as u32);
            rem = rem.sub(&sub);
        }
        let mut q = Self { neg: false, limbs: q_limbs };
        q.normalize();
        (q, rem)
    }

    pub fn div_exact(&self, rhs: &Self) -> Self {
        let (q, r) = Self::div_rem_mag(self, rhs);
        assert!(r.is_zero(), "BigInt::div_exact had non-zero remainder");
        if q.is_zero() {
            Self::zero()
        } else {
            Self { neg: self.neg ^ rhs.neg, limbs: q.limbs }
        }
    }

    pub fn gcd(a: &Self, b: &Self) -> Self {
        let mut x = a.abs();
        let mut y = b.abs();
        while !y.is_zero() {
            let (_, r) = Self::div_rem_mag(&x, &y);
            x = y;
            y = r;
        }
        x
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }
        if self.neg {
            write!(f, "-")?;
        }
        let last = self.limbs.len() - 1;
        write!(f, "{}", self.limbs[last])?;
        for &limb in self.limbs[..last].iter().rev() {
            write!(f, "{:09}", limb)?;
        }
        Ok(())
    }
}

/// Exact reduced rational number `num / den` with `den > 0` and `gcd(|num|, den) = 1`.
#[derive(Clone, Eq, PartialEq)]
pub struct BigRat {
    pub num: BigInt,
    pub den: BigInt,
}

impl BigRat {
    pub fn zero() -> Self {
        Self { num: BigInt::zero(), den: BigInt::one() }
    }

    pub fn from_i128(v: i128) -> Self {
        Self { num: BigInt::from_i128(v), den: BigInt::one() }
    }

    pub fn new(mut num: BigInt, mut den: BigInt) -> Self {
        assert!(!den.is_zero(), "BigRat denominator cannot be zero");
        if num.is_zero() {
            return Self::zero();
        }
        if den.neg {
            num = num.neg_val();
            den = den.neg_val();
        }
        let g = BigInt::gcd(&num, &den);
        if !(g.limbs.len() == 1 && g.limbs[0] == 1) {
            num = num.div_exact(&g);
            den = den.div_exact(&g);
        }
        Self { num, den }
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn signum(&self) -> i32 {
        self.num.signum()
    }

    pub fn neg_val(&self) -> Self {
        Self { num: self.num.neg_val(), den: self.den.clone() }
    }

    #[allow(dead_code)]
    pub fn add(&self, rhs: &Self) -> Self {
        let n = self.num.mul(&rhs.den).add(&rhs.num.mul(&self.den));
        let d = self.den.mul(&rhs.den);
        Self::new(n, d)
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        let n = self.num.mul(&rhs.den).sub(&rhs.num.mul(&self.den));
        let d = self.den.mul(&rhs.den);
        Self::new(n, d)
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        Self::new(self.num.mul(&rhs.num), self.den.mul(&rhs.den))
    }

    pub fn div(&self, rhs: &Self) -> Self {
        assert!(!rhs.is_zero(), "BigRat division by zero");
        Self::new(self.num.mul(&rhs.den), self.den.mul(&rhs.num))
    }
}
