// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
#![forbid(unsafe_code)]

//! Independent Safe-Rust Oracle for:
//! - E4 (Manin n=1 vs n=2 exact primitive projective zero counts),
//! - E5 (Holyhedron operator-precedence bug `j + (1 % n) != i` vs `(j + 1) % n != i` with exact i128 orientation),
//! - E6 (Order-invariant FO shadowing vs repaired explicit strict linear orders),
//! - Track B (Constructive Ehrenfeucht-Fraisse threshold profile compiler & exhaustive permutation verifier).

use std::env;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OrderedFormula {
    Bot,
    Eq(usize, usize),
    Col(usize, usize),
    Lt(usize, usize),
    Imp(Box<OrderedFormula>, Box<OrderedFormula>),
    Ex(Box<OrderedFormula>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnorderedFormula {
    Bot,
    Eq(usize, usize),
    Col(usize, usize),
    Imp(Box<UnorderedFormula>, Box<UnorderedFormula>),
    Ex(Box<UnorderedFormula>),
}

impl OrderedFormula {
    pub fn negate(a: Self) -> Self {
        Self::Imp(Box::new(a), Box::new(Self::Bot))
    }
    pub fn and(a: Self, b: Self) -> Self {
        Self::negate(Self::Imp(Box::new(a), Box::new(Self::negate(b))))
    }
    pub fn qrank(&self) -> usize {
        match self {
            Self::Bot | Self::Eq(_, _) | Self::Col(_, _) | Self::Lt(_, _) => 0,
            Self::Imp(a, b) => a.qrank().max(b.qrank()),
            Self::Ex(a) => a.qrank() + 1,
        }
    }
    pub fn eval(&self, m: usize, labels: &[Vec<bool>], rank_of: &[usize], env: &[usize]) -> bool {
        match self {
            Self::Bot => false,
            Self::Eq(x, y) => env[*x] == env[*y],
            Self::Col(i, x) => labels[*i][env[*x]],
            Self::Lt(x, y) => rank_of[env[*x]] < rank_of[env[*y]],
            Self::Imp(a, b) => !a.eval(m, labels, rank_of, env) || b.eval(m, labels, rank_of, env),
            Self::Ex(a) => {
                let mut next_env = Vec::with_capacity(env.len() + 1);
                next_env.push(0);
                next_env.extend_from_slice(env);
                for v in 0..m {
                    next_env[0] = v;
                    if a.eval(m, labels, rank_of, &next_env) {
                        return true;
                    }
                }
                false
            }
        }
    }
}

impl UnorderedFormula {
    pub fn top() -> Self {
        Self::Imp(Box::new(Self::Bot), Box::new(Self::Bot))
    }
    pub fn negate(a: Self) -> Self {
        Self::Imp(Box::new(a), Box::new(Self::Bot))
    }
    pub fn or(a: Self, b: Self) -> Self {
        Self::Imp(Box::new(Self::negate(a)), Box::new(b))
    }
    pub fn and(a: Self, b: Self) -> Self {
        Self::negate(Self::Imp(Box::new(a), Box::new(Self::negate(b))))
    }
    pub fn eval(&self, m: usize, labels: &[Vec<bool>], env: &[usize]) -> bool {
        match self {
            Self::Bot => false,
            Self::Eq(x, y) => env[*x] == env[*y],
            Self::Col(i, x) => labels[*i][env[*x]],
            Self::Imp(a, b) => !a.eval(m, labels, env) || b.eval(m, labels, env),
            Self::Ex(a) => {
                let mut next_env = Vec::with_capacity(env.len() + 1);
                next_env.push(0);
                next_env.extend_from_slice(env);
                for v in 0..m {
                    next_env[0] = v;
                    if a.eval(m, labels, &next_env) {
                        return true;
                    }
                }
                false
            }
        }
    }
}

pub fn color_code(labels: &[Vec<bool>], v: usize) -> usize {
    let mut code = 0usize;
    for (i, col) in labels.iter().enumerate() {
        if col[v] {
            code |= 1usize << i;
        }
    }
    code
}

pub fn block_order_ranks(m: usize, labels: &[Vec<bool>]) -> Vec<usize> {
    let mut verts: Vec<usize> = (0..m).collect();
    verts.sort_by_key(|&v| (color_code(labels, v), v));
    let mut rank_of = vec![0usize; m];
    for (r, &v) in verts.iter().enumerate() {
        rank_of[v] = r;
    }
    rank_of
}

pub fn block_counts(c: usize, m: usize, labels: &[Vec<bool>]) -> Vec<usize> {
    let mut counts = vec![0usize; 1usize << c];
    for v in 0..m {
        counts[color_code(labels, v)] += 1;
    }
    counts
}

pub fn canonical_model(c: usize, profile: &[usize]) -> (usize, Vec<Vec<bool>>) {
    let m: usize = profile.iter().sum();
    let mut labels = vec![vec![false; m]; c];
    let mut idx = 0usize;
    for (t, &cnt) in profile.iter().enumerate() {
        for _ in 0..cnt {
            for (i, col) in labels.iter_mut().enumerate() {
                col[idx] = ((t >> i) & 1) == 1;
            }
            idx += 1;
        }
    }
    (m, labels)
}

fn has_color_type(c: usize, t: usize, var: usize) -> UnorderedFormula {
    let mut acc = UnorderedFormula::top();
    for i in 0..c {
        let lit = if ((t >> i) & 1) == 1 {
            UnorderedFormula::Col(i, var)
        } else {
            UnorderedFormula::negate(UnorderedFormula::Col(i, var))
        };
        acc = UnorderedFormula::and(acc, lit);
    }
    acc
}

fn at_least_n(c: usize, t: usize, r: usize) -> UnorderedFormula {
    let mut body = UnorderedFormula::top();
    for i in 0..r {
        body = UnorderedFormula::and(body, has_color_type(c, t, i));
    }
    for i in 0..r {
        for j in (i + 1)..r {
            body = UnorderedFormula::and(body, UnorderedFormula::negate(UnorderedFormula::Eq(i, j)));
        }
    }
    for _ in 0..r {
        body = UnorderedFormula::Ex(Box::new(body));
    }
    body
}

fn exactly_n(c: usize, t: usize, r: usize) -> UnorderedFormula {
    UnorderedFormula::and(at_least_n(c, t, r), UnorderedFormula::negate(at_least_n(c, t, r + 1)))
}

fn profile_sentence(c: usize, thresh: usize, profile: &[usize]) -> UnorderedFormula {
    let mut acc = UnorderedFormula::top();
    for (t, &cnt) in profile.iter().enumerate() {
        let clause = if cnt < thresh {
            exactly_n(c, t, cnt)
        } else {
            at_least_n(c, t, thresh)
        };
        acc = UnorderedFormula::and(acc, clause);
    }
    acc
}

fn enumerate_profiles(k: usize, thresh: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
    if cur.len() == k {
        out.push(cur.clone());
        return;
    }
    for v in 0..=thresh {
        cur.push(v);
        enumerate_profiles(k, thresh, cur, out);
        cur.pop();
    }
}

pub fn compile_to_unordered(c: usize, phi: &OrderedFormula) -> (UnorderedFormula, usize, usize) {
    let thresh = (1usize << phi.qrank()) - 1;
    let mut profiles = Vec::new();
    let mut cur = Vec::new();
    enumerate_profiles(1usize << c, thresh, &mut cur, &mut profiles);
    let total_profiles = profiles.len();
    let mut acc = UnorderedFormula::Bot;
    let mut accepting = 0usize;
    for prof in &profiles {
        let (m, labels) = canonical_model(c, prof);
        let ranks = block_order_ranks(m, &labels);
        if phi.eval(m, &labels, &ranks, &[]) {
            accepting += 1;
            acc = UnorderedFormula::or(acc, profile_sentence(c, thresh, prof));
        }
    }
    (acc, total_profiles, accepting)
}

fn next_permutation(a: &mut [usize]) -> bool {
    if a.len() < 2 {
        return false;
    }
    let mut i = a.len() - 2;
    while a[i] >= a[i + 1] {
        if i == 0 {
            return false;
        }
        i -= 1;
    }
    let mut j = a.len() - 1;
    while a[j] <= a[i] {
        j -= 1;
    }
    a.swap(i, j);
    a[i + 1..].reverse();
    true
}

pub fn is_order_invariant_on(m: usize, labels: &[Vec<bool>], phi: &OrderedFormula) -> (bool, usize) {
    let mut perm: Vec<usize> = (0..m).collect();
    let first = phi.eval(m, labels, &perm, &[]);
    let mut count = 1usize;
    while next_permutation(&mut perm) {
        count += 1;
        if phi.eval(m, labels, &perm, &[]) != first {
            return (false, count);
        }
    }
    (true, count)
}

// --- E4: Exact Primitive Projective Zeros of x0 = 0 ---
pub fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

pub fn count_p1_zeros(bound: i64) -> usize {
    let mut count = 0usize;
    for x1 in 0..=bound {
        if gcd_u64(0, x1.unsigned_abs()) == 1 {
            count += 1;
        }
    }
    count
}

pub fn count_p2_zeros(bound: i64) -> usize {
    let mut count = 0usize;
    for x1 in 0..=bound {
        for x2 in -bound..=bound {
            if x1 == 0 && x2 < 0 {
                continue;
            }
            if x1 == 0 && x2 == 0 {
                continue;
            }
            if gcd_u64(gcd_u64(0, x1.unsigned_abs()), x2.unsigned_abs()) == 1 {
                count += 1;
            }
        }
    }
    count
}

// --- E5: Exact i128 Segment Intersection & Polygon Precedence Check ---
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pt2 {
    pub x: i64,
    pub y: i64,
}

pub fn orient128(a: Pt2, b: Pt2, c: Pt2) -> i8 {
    let dx1 = (b.x as i128) - (a.x as i128);
    let dy1 = (b.y as i128) - (a.y as i128);
    let dx2 = (c.x as i128) - (a.x as i128);
    let dy2 = (c.y as i128) - (a.y as i128);
    let cross = dx1 * dy2 - dy1 * dx2;
    if cross > 0 {
        1
    } else if cross < 0 {
        -1
    } else {
        0
    }
}

fn on_seg_collinear(a: Pt2, b: Pt2, p: Pt2) -> bool {
    p.x >= a.x.min(b.x) && p.x <= a.x.max(b.x) && p.y >= a.y.min(b.y) && p.y <= a.y.max(b.y)
}

pub fn segments_intersect(a: Pt2, b: Pt2, c: Pt2, d: Pt2) -> bool {
    let o1 = orient128(a, b, c);
    let o2 = orient128(a, b, d);
    let o3 = orient128(c, d, a);
    let o4 = orient128(c, d, b);
    if o1 != o2 && o3 != o4 {
        return true;
    }
    if o1 == 0 && on_seg_collinear(a, b, c) {
        return true;
    }
    if o2 == 0 && on_seg_collinear(a, b, d) {
        return true;
    }
    if o3 == 0 && on_seg_collinear(c, d, a) {
        return true;
    }
    if o4 == 0 && on_seg_collinear(c, d, b) {
        return true;
    }
    false
}

pub fn check_polygon(verts: &[Pt2], buggy_precedence: bool) -> bool {
    let n = verts.len();
    if n < 3 {
        return false;
    }
    for i in 0..n {
        for j in 0..n {
            let cond_wrap = if buggy_precedence {
                j + (1 % n) != i
            } else {
                (j + 1) % n != i
            };
            if i != j && (i + 1) % n != j && cond_wrap {
                let a = verts[i];
                let b = verts[(i + 1) % n];
                let c = verts[j];
                let d = verts[(j + 1) % n];
                if segments_intersect(a, b, c, d) {
                    return false;
                }
            }
        }
    }
    true
}

pub fn phi_lts() -> OrderedFormula {
    OrderedFormula::Ex(Box::new(OrderedFormula::Ex(Box::new(OrderedFormula::and(
        OrderedFormula::Lt(1, 0),
        OrderedFormula::Col(0, 1),
    )))))
}

pub fn has_red_and_two() -> OrderedFormula {
    OrderedFormula::and(
        OrderedFormula::Ex(Box::new(OrderedFormula::Col(0, 0))),
        OrderedFormula::Ex(Box::new(OrderedFormula::Ex(Box::new(OrderedFormula::Lt(
            1, 0,
        ))))),
    )
}

fn verify_json() -> String {
    // E4
    let e4_p1_b10 = count_p1_zeros(10);
    let e4_p1_b50 = count_p1_zeros(50);
    let e4_p2_b10 = count_p2_zeros(10);

    // E5
    let tri = [Pt2 { x: 0, y: 0 }, Pt2 { x: 1, y: 0 }, Pt2 { x: 0, y: 1 }];
    let sq = [
        Pt2 { x: 0, y: 0 },
        Pt2 { x: 1, y: 0 },
        Pt2 { x: 1, y: 1 },
        Pt2 { x: 0, y: 1 },
    ];
    let pent = [
        Pt2 { x: 0, y: 0 },
        Pt2 { x: 2, y: 0 },
        Pt2 { x: 3, y: 2 },
        Pt2 { x: 1, y: 3 },
        Pt2 { x: -1, y: 2 },
    ];
    let e5_buggy_tri = check_polygon(&tri, true);
    let e5_buggy_sq = check_polygon(&sq, true);
    let e5_fixed_tri = check_polygon(&tri, false);
    let e5_fixed_sq = check_polygon(&sq, false);
    let e5_fixed_pent = check_polygon(&pent, false);

    // E6
    let phi = phi_lts();
    let labels0 = vec![vec![true, false]];
    let labels1 = vec![vec![false, true]];
    let e6_std_l0 = phi.eval(2, &labels0, &[0, 1], &[]);
    let e6_rev_l0 = phi.eval(2, &labels0, &[1, 0], &[]);
    let e6_std_l1 = phi.eval(2, &labels1, &[0, 1], &[]);
    let (e6_phi_inv, _) = is_order_invariant_on(2, &labels0, &phi);

    // Track B: Compile has_red_and_two (c=1, q=2, T=3, 16 profiles) & verify against ALL
    // colorings and ALL m! linear orders for m in 0..=5!
    let psi_ord = has_red_and_two();
    let (psi_unord, total_profs, accepting_profs) = compile_to_unordered(1, &psi_ord);
    let mut total_checks = 0usize;
    let mut mismatches = 0usize;
    for m in 0..=5usize {
        for mask in 0..(1usize << m) {
            let col: Vec<bool> = (0..m).map(|v| ((mask >> v) & 1) == 1).collect();
            let labels = vec![col];
            let unord_val = psi_unord.eval(m, &labels, &[]);
            let mut perm: Vec<usize> = (0..m).collect();
            loop {
                total_checks += 1;
                let ord_val = psi_ord.eval(m, &labels, &perm, &[]);
                if ord_val != unord_val {
                    mismatches += 1;
                }
                if !next_permutation(&mut perm) {
                    break;
                }
            }
        }
    }

    format!(
        "{{\n  \"engine\": \"rust\",\n  \"e4_p1_b10\": {e4_p1_b10},\n  \"e4_p1_b50\": {e4_p1_b50},\n  \"e4_p2_b10\": {e4_p2_b10},\n  \"e5_buggy_tri\": {e5_buggy_tri},\n  \"e5_buggy_sq\": {e5_buggy_sq},\n  \"e5_fixed_tri\": {e5_fixed_tri},\n  \"e5_fixed_sq\": {e5_fixed_sq},\n  \"e5_fixed_pent\": {e5_fixed_pent},\n  \"e6_std_l0\": {e6_std_l0},\n  \"e6_rev_l0\": {e6_rev_l0},\n  \"e6_std_l1\": {e6_std_l1},\n  \"e6_phi_inv\": {e6_phi_inv},\n  \"track_b_profiles_total\": {total_profs},\n  \"track_b_profiles_accepting\": {accepting_profs},\n  \"track_b_exhaustive_checks\": {total_checks},\n  \"track_b_mismatches\": {mismatches}\n}}"
    )
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.iter().any(|a| a == "--help") {
        println!("Usage: lts-errata-oracle [--verify-json]");
    } else {
        println!("{}", verify_json());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_e4_counts() {
        assert_eq!(count_p1_zeros(1), 1);
        assert_eq!(count_p1_zeros(10), 1);
        assert_eq!(count_p1_zeros(50), 1);
        assert_eq!(count_p2_zeros(10), 128);
    }

    #[test]
    fn test_e5_precedence_bug_and_repair() {
        let tri = [Pt2 { x: 0, y: 0 }, Pt2 { x: 1, y: 0 }, Pt2 { x: 0, y: 1 }];
        let sq = [
            Pt2 { x: 0, y: 0 },
            Pt2 { x: 1, y: 0 },
            Pt2 { x: 1, y: 1 },
            Pt2 { x: 0, y: 1 },
        ];
        assert!(!check_polygon(&tri, true));
        assert!(!check_polygon(&sq, true));
        assert!(check_polygon(&tri, false));
        assert!(check_polygon(&sq, false));
        // Negative test: self-intersecting bowtie fails EVEN under repaired precedence!
        let bowtie = [
            Pt2 { x: 0, y: 0 },
            Pt2 { x: 1, y: 1 },
            Pt2 { x: 1, y: 0 },
            Pt2 { x: 0, y: 1 },
        ];
        assert!(!check_polygon(&bowtie, false));
    }

    #[test]
    fn test_e6_non_invariance() {
        let phi = phi_lts();
        let l0 = vec![vec![true, false]];
        assert!(phi.eval(2, &l0, &[0, 1], &[]));
        assert!(!phi.eval(2, &l0, &[1, 0], &[]));
        assert!(!is_order_invariant_on(2, &l0, &phi).0);
    }

    #[test]
    fn test_track_b_compiler_exhaustive() {
        let psi_ord = has_red_and_two();
        let (psi_unord, total, accepting) = compile_to_unordered(1, &psi_ord);
        assert_eq!(total, 16);
        assert_eq!(accepting, 11);
        for m in 0..=4usize {
            for mask in 0..(1usize << m) {
                let col: Vec<bool> = (0..m).map(|v| ((mask >> v) & 1) == 1).collect();
                let labels = vec![col];
                let expected = psi_unord.eval(m, &labels, &[]);
                let mut perm: Vec<usize> = (0..m).collect();
                loop {
                    assert_eq!(psi_ord.eval(m, &labels, &perm, &[]), expected);
                    if !next_permutation(&mut perm) {
                        break;
                    }
                }
            }
        }
    }
}
