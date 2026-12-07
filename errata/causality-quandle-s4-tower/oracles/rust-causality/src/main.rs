#![forbid(unsafe_code)]
#![deny(warnings)]

use std::collections::{BTreeMap, HashSet};
use std::env;
use std::fs;
use std::path::PathBuf;

/// Exact finite group trait for independent computational verification.
trait FiniteGroup: Copy + Eq + std::hash::Hash {
    fn all() -> Vec<Self>;
    fn mul(self, other: Self) -> Self;
    fn inv(self) -> Self;
    fn qconj(self, y: Self) -> Self {
        y.inv().mul(self).mul(y)
    }
    fn qconji(self, y: Self) -> Self {
        y.mul(self).mul(y.inv())
    }
}

/// Dihedral group D_n (order 2n) represented directly as (r, f) with r in 0..n.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
struct Dih {
    n: usize,
    r: usize,
    f: bool,
}

impl Dih {
    fn all_for(n: usize) -> Vec<Self> {
        let mut out = Vec::with_capacity(2 * n);
        for f in [false, true] {
            for r in 0..n {
                out.push(Self { n, r, f });
            }
        }
        out
    }
    fn mul(self, b: Self) -> Self {
        let r = if !self.f {
            (self.r + b.r) % self.n
        } else {
            (self.r + self.n - (b.r % self.n)) % self.n
        };
        Self { n: self.n, r, f: self.f ^ b.f }
    }
    fn inv(self) -> Self {
        if self.f {
            self
        } else {
            Self { n: self.n, r: (self.n - (self.r % self.n)) % self.n, f: false }
        }
    }
    fn qconj(self, y: Self) -> Self {
        y.inv().mul(self).mul(y)
    }
    fn qconji(self, y: Self) -> Self {
        y.mul(self).mul(y.inv())
    }
}

/// S_4 represented as literal permutations of {0, 1, 2, 3}
/// (completely independent of Lean's V_4 x| S_3 semidirect representation!).
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Ord, PartialOrd)]
struct Perm4([u8; 4]);

impl FiniteGroup for Perm4 {
    fn all() -> Vec<Self> {
        let mut res = Vec::with_capacity(24);
        for a in 0..4u8 {
            for b in 0..4u8 {
                if b == a { continue; }
                for c in 0..4u8 {
                    if c == a || c == b { continue; }
                    let d = 6 - a - b - c;
                    res.push(Perm4([a, b, c, d]));
                }
            }
        }
        res
    }
    fn mul(self, other: Self) -> Self {
        let mut p = [0u8; 4];
        for (i, slot) in p.iter_mut().enumerate() {
            *slot = self.0[other.0[i] as usize];
        }
        Perm4(p)
    }
    fn inv(self) -> Self {
        let mut p = [0u8; 4];
        for (i, &val) in self.0.iter().enumerate() {
            p[val as usize] = i as u8;
        }
        Perm4(p)
    }
}

/// SL(2, F_3) represented as literal 2x2 matrices over F_3 with det == 1 mod 3
/// (completely independent of Lean's Q_8 x| Z/3 semidirect representation!).
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
struct SL2F3([u8; 4]);

impl FiniteGroup for SL2F3 {
    fn all() -> Vec<Self> {
        let mut res = Vec::with_capacity(24);
        for a in 0..3u8 {
            for b in 0..3u8 {
                for c in 0..3u8 {
                    for d in 0..3u8 {
                        let det = (a * d + 3 - (b * c) % 3) % 3;
                        if det == 1 {
                            res.push(SL2F3([a, b, c, d]));
                        }
                    }
                }
            }
        }
        res
    }
    fn mul(self, o: Self) -> Self {
        let [a, b, c, d] = self.0;
        let [e, f, g, h] = o.0;
        SL2F3([
            (a * e + b * g) % 3,
            (a * f + b * h) % 3,
            (c * e + d * g) % 3,
            (c * f + d * h) % 3,
        ])
    }
    fn inv(self) -> Self {
        let [a, b, c, d] = self.0;
        SL2F3([d, (3 - b) % 3, (3 - c) % 3, a])
    }
}

/// A_5 represented as even permutations of {0, 1, 2, 3, 4} (order 60, non-solvable simple group).
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
struct Alt5([u8; 5]);

impl FiniteGroup for Alt5 {
    fn all() -> Vec<Self> {
        let mut res = Vec::with_capacity(60);
        for a in 0..5u8 {
            for b in 0..5u8 {
                if b == a { continue; }
                for c in 0..5u8 {
                    if c == a || c == b { continue; }
                    for d in 0..5u8 {
                        if d == a || d == b || d == c { continue; }
                        let e = 10 - a - b - c - d;
                        let arr = [a, b, c, d, e];
                        let mut invs = 0usize;
                        for i in 0..5 {
                            for j in (i + 1)..5 {
                                if arr[i] > arr[j] { invs += 1; }
                            }
                        }
                        if invs.is_multiple_of(2) {
                            res.push(Alt5(arr));
                        }
                    }
                }
            }
        }
        res
    }
    fn mul(self, o: Self) -> Self {
        let mut p = [0u8; 5];
        for (i, slot) in p.iter_mut().enumerate() {
            *slot = self.0[o.0[i] as usize];
        }
        Alt5(p)
    }
    fn inv(self) -> Self {
        let mut p = [0u8; 5];
        for (i, &val) in self.0.iter().enumerate() {
            p[val as usize] = i as u8;
        }
        Alt5(p)
    }
}

fn dih_hh_formula(n: usize) -> usize {
    if n % 2 == 1 {
        n * n * n + 3 * n * n + 4 * n
    } else {
        n * n * n + 6 * n * n + 16 * n
    }
}

fn dih_hh_bruteforce(n: usize) -> usize {
    let elems = Dih::all_for(n);
    let mut total = 0usize;
    for &x3 in &elems {
        let deg = elems.iter().filter(|&&x1| x1.mul(x3) == x3.mul(x1)).count();
        total += deg * deg;
    }
    total
}

fn dih_subquandle_size(seeds: &[Dih]) -> usize {
    let mut closure: Vec<Dih> = Vec::new();
    let mut seen: HashSet<Dih> = HashSet::new();
    for &s in seeds {
        if seen.insert(s) {
            closure.push(s);
        }
    }
    let mut i = 0;
    while i < closure.len() {
        let a = closure[i];
        let cur_len = closure.len();
        for j in 0..cur_len {
            let b = closure[j];
            for cand in [a.qconj(b), a.qconji(b), b.qconj(a), b.qconji(a)] {
                if seen.insert(cand) {
                    closure.push(cand);
                }
            }
        }
        i += 1;
    }
    closure.len()
}

/// Exact 45-crossing L_1 solver on D_n (returning total count, true enhanced poly, and arc-size poly).
fn solve_l1_dih(n: usize) -> (usize, BTreeMap<usize, usize>, BTreeMap<usize, usize>) {
    let elems = Dih::all_for(n);
    // Precompute wing solutions for every conjugate pair (x7, x8): map (x7, x8) -> Vec<(outC, outM, all_wing_arcs)>
    let mut total = 0usize;
    let mut subq_poly: BTreeMap<usize, usize> = BTreeMap::new();
    let mut arc_poly: BTreeMap<usize, usize> = BTreeMap::new();

    // Precompute clasp variety solutions for each (u, v) where u = twistX13, v = twistX14
    let twist = |x7: Dih, x8: Dih| -> [Dih; 6] {
        let x9 = x8.qconj(x7);
        let x10 = x7.qconji(x9);
        let x11 = x9.qconj(x10);
        let x12 = x10.qconji(x11);
        let x13 = x11.qconj(x12);
        let x14 = x12.qconji(x13);
        [x9, x10, x11, x12, x13, x14]
    };

    // Solve all 45 crossings directly by branching over (x1, x3, x26) plus checking all (x6, x7, x28)
    for &x1 in &elems {
        for &x3 in &elems {
            if x1.mul(x3) != x3.mul(x1) { continue; }
            for &x26 in &elems {
                if x1.mul(x26) != x26.mul(x1) { continue; }
                // For central-by-metabelian D_n, x5=x3, x4=x3, x2=x1, x27=x26, x7=x28=x26, x6=x3 |>^-1 x26
                let x7 = x26;
                let x6 = x3.qconji(x26);
                let x8 = x7.qconj(x6);
                let tw = twist(x7, x8);
                let (u, v) = (tw[4], tw[5]);
                let t = v.inv().mul(u);
                // Enumerate ALL alpha in D_n satisfying alpha = t^-1 * alpha^-1 * t * alpha * t
                let mut lifts = Vec::new();
                for &alpha in &elems {
                    let rhs = t.inv().mul(alpha.inv()).mul(t).mul(alpha).mul(t);
                    if alpha == rhs {
                        let k = alpha.mul(v.inv());
                        let p = u.qconj(k);
                        let q = v.qconj(k);
                        let x19 = p.qconj(v);
                        let x20 = q.qconj(v);
                        let x21 = q.qconj(u);
                        let x22 = p.qconj(u);
                        let x17 = v.qconji(x21);
                        let x18 = u.qconji(x21);
                        assert_eq!(x17.qconj(x22), x20);
                        assert_eq!(x18.qconj(x22), x19);
                        let x23 = x21.qconji(x20);
                        let x24 = x22.qconji(x20);
                        let out26 = x23.qconj(x19);
                        let out25 = x24.qconj(x19);
                        assert_eq!(out26, x7);
                        assert_eq!(out25, x8);
                        lifts.push([p, q, x17, x18, x19, x20, x21, x22, x23, x24]);
                    }
                }
                for l_arcs in &lifts {
                    for r_arcs in &lifts {
                        total += 1;
                        let mut arc_set: HashSet<Dih> = HashSet::new();
                        for a in [x1, x3, x26, x6, x7, x8] { arc_set.insert(a); }
                        for &a in &tw { arc_set.insert(a); }
                        for &a in l_arcs { arc_set.insert(a); }
                        for &a in r_arcs { arc_set.insert(a); }
                        *arc_poly.entry(arc_set.len()).or_insert(0) += 1;
                        let subq = dih_subquandle_size(&[x1, x3, x26]);
                        *subq_poly.entry(subq).or_insert(0) += 1;
                    }
                }
            }
        }
    }
    (total, subq_poly, arc_poly)
}

struct GroupClaspReport {
    order: usize,
    hh_count: usize,
    nonbranch_hh: usize,
    branch_hh: usize,
    wing_mult_1: usize,
    wing_mult_gt1: usize,
    wing_bad_outputs: usize,
    l1_exact: usize,
    tower_l0_l4: [u64; 5],
}

fn analyze_group<G: FiniteGroup>() -> GroupClaspReport {
    let elems = G::all();
    let order = elems.len();

    // 1. Enumerate all conjugate pairs (x7, x8 = x7 |> x6) via (x7, x6)
    let mut conj_pairs: HashSet<(G, G)> = HashSet::new();
    for &x7 in &elems {
        for &x6 in &elems {
            conj_pairs.insert((x7, x7.qconj(x6)));
        }
    }

    // 2. For every (x7, x8) in conj_pairs, solve ClaspCore via variety and check outputs!
    let mut wing_mult_1 = 0usize;
    let mut wing_mult_gt1 = 0usize;
    let mut wing_bad_outputs = 0usize;
    let mut pair_mult: std::collections::HashMap<(G, G), usize> = std::collections::HashMap::new();

    for &(x7, x8) in &conj_pairs {
        let x9 = x8.qconj(x7);
        let x10 = x7.qconji(x9);
        let x11 = x9.qconj(x10);
        let x12 = x10.qconji(x11);
        let u = x11.qconj(x12);
        let v = x12.qconji(u);
        let t = v.inv().mul(u);
        let mut distinct_pq: HashSet<(G, G)> = HashSet::new();
        for &alpha in &elems {
            if alpha == t.inv().mul(alpha.inv()).mul(t).mul(alpha).mul(t) {
                let k = alpha.mul(v.inv());
                let p = u.qconj(k);
                let q = v.qconj(k);
                if distinct_pq.insert((p, q)) {
                    let x19 = p.qconj(v);
                    let x20 = q.qconj(v);
                    let x21 = q.qconj(u);
                    let x22 = p.qconj(u);
                    let out26 = x21.qconji(x20).qconj(x19);
                    let out25 = x22.qconji(x20).qconj(x19);
                    if out26 != x7 || out25 != x8 {
                        wing_bad_outputs += 1;
                    }
                }
            }
        }
        let mult = distinct_pq.len();
        if mult == 1 {
            wing_mult_1 += 1;
        } else {
            wing_mult_gt1 += 1;
        }
        pair_mult.insert((x7, x8), mult);
    }

    // 3. Enumerate H#H triples and exact L_m counts (when wing_bad_outputs == 0)
    let mut hh_count = 0usize;
    let mut nonbranch_hh = 0usize;
    let mut branch_hh = 0usize;
    let mut tower = [0u64; 5];

    for &x3 in &elems {
        let cent: Vec<G> = elems.iter().copied().filter(|&x| x.mul(x3) == x3.mul(x)).collect();
        for &x1 in &cent {
            for &x4 in &cent {
                hh_count += 1;
                let x6 = x1.qconji(x4);
                let x8 = x4.qconj(x6);
                let mult = *pair_mult.get(&(x4, x8)).unwrap_or(&1) as u64;
                let block_mult = mult * mult;
                if block_mult == 1 {
                    nonbranch_hh += 1;
                } else {
                    branch_hh += 1;
                }
                let mut pow_m = 1u64;
                for slot in &mut tower {
                    *slot += pow_m;
                    pow_m *= block_mult;
                }
            }
        }
    }

    GroupClaspReport {
        order,
        hh_count,
        nonbranch_hh,
        branch_hh,
        wing_mult_1,
        wing_mult_gt1,
        wing_bad_outputs,
        l1_exact: tower[1] as usize,
        tower_l0_l4: tower,
    }
}

fn is_prime(n: usize) -> bool {
    if n < 2 { return false; }
    let mut d = 2;
    while d * d <= n {
        if n.is_multiple_of(d) { return false; }
        d += 1;
    }
    true
}

/// Composite Simpson integration of 1 / ln(t) on [a, b] with `steps` (even).
fn simpson_inv_ln(a: f64, b: f64, steps: usize) -> f64 {
    let h = (b - a) / (steps as f64);
    let mut sum = 1.0 / a.ln() + 1.0 / b.ln();
    for i in 1..steps {
        let x = a + (i as f64) * h;
        let w = if i % 2 == 1 { 4.0 } else { 2.0 };
        sum += w / x.ln();
    }
    sum * h / 3.0
}

fn verify_skewes(limit: usize) -> (Vec<usize>, bool, f64) {
    // li(2) = 1.0451637801174928
    const LI2: f64 = 1.045_163_780_117_493;
    let mut offset_failures = Vec::new();
    let mut principal_all_exceed = true;
    let mut min_margin = f64::INFINITY;
    let mut pi = 0usize;
    let mut offset_li = 0.0f64;

    for n in 2..=limit {
        if is_prime(n) {
            pi += 1;
        }
        if n > 2 {
            offset_li += simpson_inv_ln((n - 1) as f64, n as f64, 16);
        }
        let principal_li = LI2 + offset_li;
        if (pi as f64) > offset_li {
            offset_failures.push(n);
        }
        let margin = principal_li - (pi as f64);
        if margin <= 0.0 {
            principal_all_exceed = false;
        }
        if margin < min_margin {
            min_margin = margin;
        }
    }
    (offset_failures, principal_all_exceed, min_margin)
}

/// Safe bounded arithmetic evaluator rejecting `**` (matching Lean `SafeExpr.evalBounded`).
fn safe_lint_accepts(s: &str) -> bool {
    if s.is_empty() || s.contains("**") {
        return false;
    }
    s.chars().all(|c| c.is_ascii_digit() || matches!(c, ' ' | '\t' | '+' | '*' | '(' | ')'))
}

fn main() {
    // 1. Dihedral D_1..D_30 exact formula vs brute force
    let mut dih_results = Vec::new();
    for n in 1..=30usize {
        let bf = dih_hh_bruteforce(n);
        let fm = dih_hh_formula(n);
        assert_eq!(bf, fm, "D_{n} formula mismatch!");
        dih_results.push((n, bf));
    }

    // 2. Exact 45-crossing L_1 on D_3..D_7 + D_5 polynomial decomposition
    let mut dih_l1 = Vec::new();
    let mut d5_subq_str = String::new();
    let mut d5_arc_str = String::new();
    for n in 3..=7usize {
        let (cnt, subq, arc) = solve_l1_dih(n);
        assert_eq!(cnt, dih_hh_formula(n), "D_{n} L_1 != H#H!");
        dih_l1.push((n, cnt));
        if n == 5 {
            d5_subq_str = format!("{subq:?}");
            d5_arc_str = format!("{arc:?}");
        }
    }

    // 3. Independent group reports: S_4 (Perm4), SL(2, F_3) (matrices), A_5 (Alt5)
    let s4 = analyze_group::<Perm4>();
    assert_eq!(s4.order, 24);
    assert_eq!(s4.hh_count, 1032);
    assert_eq!(s4.nonbranch_hh, 744);
    assert_eq!(s4.branch_hh, 288);
    assert_eq!(s4.wing_mult_1 + s4.wing_mult_gt1, 146);
    assert_eq!(s4.wing_bad_outputs, 0);
    assert_eq!(s4.tower_l0_l4, [1032, 5352, 74472, 1180392, 18875112]);

    let sl23 = analyze_group::<SL2F3>();
    assert_eq!(sl23.order, 24);
    assert_eq!(sl23.hh_count, 1824);
    assert_eq!(sl23.branch_hh, 0);
    assert_eq!(sl23.wing_mult_gt1, 0);
    assert_eq!(sl23.wing_bad_outputs, 0);
    assert_eq!(sl23.tower_l0_l4, [1824, 1824, 1824, 1824, 1824]);

    let a5 = analyze_group::<Alt5>();
    assert_eq!(a5.order, 60);
    assert_eq!(a5.hh_count, 4620);
    assert!(a5.wing_mult_gt1 > 0);

    // 4. Skewes verification up to n = 10,000
    let (offset_fails, principal_ok, min_margin) = verify_skewes(10_000);
    assert_eq!(offset_fails, vec![2, 3, 4, 5, 7]);
    assert!(principal_ok);

    // 5. Safe lint guard check
    assert!(!safe_lint_accepts("2**2**2**2**2"));
    assert!(!safe_lint_accepts("2**2**2**2**2**2"));
    assert!(safe_lint_accepts("2 + 3 * (4 + 5)"));

    let json = format!(
        r#"{{
  "engine": "safe-rust",
  "forbid_unsafe": true,
  "dihedral_d1_to_d30_all_match": true,
  "dihedral_d3_to_d9": [{}, {}, {}, {}, {}, {}, {}],
  "dihedral_l1_d3_to_d7": [{}, {}, {}, {}, {}],
  "d5_true_subquandle_poly": "{}",
  "d5_arc_count_poly": "{}",
  "s4": {{
    "order": {},
    "hh_count": {},
    "nonbranch_hh": {},
    "branch_hh": {},
    "wing_mult_1": {},
    "wing_mult_4": {},
    "wing_bad_outputs": {},
    "tower_l0_l4": [{}, {}, {}, {}, {}]
  }},
  "sl23": {{
    "order": {},
    "hh_count": {},
    "branch_hh": {},
    "wing_bad_outputs": {},
    "tower_l0_l4": [{}, {}, {}, {}, {}]
  }},
  "a5": {{
    "order": {},
    "hh_count": {},
    "nonbranch_hh": {},
    "branch_hh": {},
    "wing_mult_1": {},
    "wing_mult_gt1": {},
    "wing_bad_outputs": {},
    "l1_exact": {}
  }},
  "skewes_n_to_10000": {{
    "offset_Li_failures": {:?},
    "principal_li_always_exceeds_pi": {},
    "min_margin_li_minus_pi": {:.6}
  }},
  "safe_lint_dos_rejected": true
}}
"#,
        dih_results[2].1, dih_results[3].1, dih_results[4].1, dih_results[5].1,
        dih_results[6].1, dih_results[7].1, dih_results[8].1,
        dih_l1[0].1, dih_l1[1].1, dih_l1[2].1, dih_l1[3].1, dih_l1[4].1,
        d5_subq_str, d5_arc_str,
        s4.order, s4.hh_count, s4.nonbranch_hh, s4.branch_hh,
        s4.wing_mult_1, s4.wing_mult_gt1, s4.wing_bad_outputs,
        s4.tower_l0_l4[0], s4.tower_l0_l4[1], s4.tower_l0_l4[2], s4.tower_l0_l4[3], s4.tower_l0_l4[4],
        sl23.order, sl23.hh_count, sl23.branch_hh, sl23.wing_bad_outputs,
        sl23.tower_l0_l4[0], sl23.tower_l0_l4[1], sl23.tower_l0_l4[2], sl23.tower_l0_l4[3], sl23.tower_l0_l4[4],
        a5.order, a5.hh_count, a5.nonbranch_hh, a5.branch_hh,
        a5.wing_mult_1, a5.wing_mult_gt1, a5.wing_bad_outputs, a5.l1_exact,
        offset_fails, principal_ok, min_margin
    );

    if let Some(out_path) = env::args().nth(1) {
        fs::write(PathBuf::from(out_path), &json).expect("write json");
    }
    print!("{json}");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fan_d5_refuted_and_true_counts() {
        assert_eq!(dih_hh_bruteforce(3), 66);
        assert_eq!(dih_hh_bruteforce(4), 224);
        assert_eq!(dih_hh_bruteforce(5), 220);
        assert_ne!(dih_hh_bruteforce(5), 160);
        assert_eq!(dih_hh_bruteforce(6), 528);
        assert_eq!(dih_hh_bruteforce(7), 518);
    }

    #[test]
    fn test_s4_and_sl23_contrast() {
        let s4 = analyze_group::<Perm4>();
        let sl = analyze_group::<SL2F3>();
        assert_eq!(s4.tower_l0_l4, [1032, 5352, 74472, 1180392, 18875112]);
        assert_eq!(sl.tower_l0_l4, [1824, 1824, 1824, 1824, 1824]);
    }

    #[test]
    fn test_skewes_offset_collapse() {
        let (fails, ok, _) = verify_skewes(500);
        assert_eq!(fails, vec![2, 3, 4, 5, 7]);
        assert!(ok);
    }

    #[test]
    fn test_safe_lint_guard() {
        assert!(!safe_lint_accepts("2**2**2**2**2"));
        assert!(safe_lint_accepts("10 + 20 * 30"));
    }
}
