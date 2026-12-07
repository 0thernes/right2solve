// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

#![forbid(unsafe_code)]
#![deny(warnings)]
//! Independent Safe Rust Verification Oracle (`lts-forensic-soundness-frontier`).
//!
//! Strictly outside the Lean 4 trust base; zero external crate dependencies.
//! Verifies:
//!   1. Exact Kaprekar `C_d` max-min operator against direct integer subtraction
//!      on 100,000 randomized multi-digit integers (`n = 2..18`).
//!   2. Exhaustive exact Kaprekar cycle enumeration over ALL canonical output
//!      histograms for `n = 1..max_n` (default 32, confirming OEIS A164735,
//!      OEIS A164736, 4-cycles, 6-cycles, and 7-cycles).
//!   3. Exact `Mo474314Disproof` (`graphR` 24v & `graphG` 48v, verbatim from
//!      `proofs/mo-474314.lean`) vertex connectivity via Edmonds-Karp
//!      node-splitting max-flow across ALL non-adjacent pairs (`kappa(R) = 7`,
//!      `kappa(G) = 3`), exact chromatic bounds (`chi(R) = 4`, `chi(G) >= 6`
//!      via `K_6 = {0, 1, 2, 27, 28, 29}`), and explicit 3-vertex cut `{0, 1, 2}`.

use std::collections::{HashMap, HashSet, VecDeque};
use std::env;
use std::fs::File;
use std::io::Write;

type Hist = [u32; 10];

fn adj_rs(r: usize, s: usize) -> [i32; 10] {
    let mut a = [0i32; 10];
    a[10 - s] += 1;
    a[9 - s] -= 1;
    a[r - 1] += 1;
    a[r] -= 1;
    a
}

fn kap_step(h: Hist) -> Option<Hist> {
    let width: u32 = h.iter().sum();
    let m = width / 2;
    let p = width % 2;
    let mut l = [0u32; 11];
    let mut u = [0u32; 11];
    for k in 1..=10 {
        l[k] = l[k - 1] + h[k - 1];
        u[k] = u[k - 1] + h[10 - k];
    }
    let mut big_c = [0u32; 10];
    for d in 1..=9 {
        let mut best = 0u32;
        for y in 0..=(9 - d) {
            let v = m.min(u[10 - d - y].min(l[y + 1]));
            if v > best {
                best = v;
            }
        }
        big_c[d] = best;
    }
    let mut c = [0u32; 10];
    c[0] = m - big_c[1];
    for d in 1..=8 {
        c[d] = big_c[d] - big_c[d + 1];
    }
    c[9] = big_c[9];
    let mut r = 0usize;
    let mut s = 0usize;
    for (d, &val) in c.iter().enumerate().skip(1) {
        if val > 0 {
            if r == 0 {
                r = d;
            }
            s = d;
        }
    }
    if r == 0 || (r == 1 && s == 1 && c[1] == 1) {
        return None;
    }
    let adj = adj_rs(r, s);
    let mut out = [0u32; 10];
    let base: [i32; 10] = [
        c[9] as i32,
        (c[1] + c[8]) as i32,
        (c[2] + c[7]) as i32,
        (c[3] + c[6]) as i32,
        (c[4] + c[5]) as i32,
        (c[4] + c[5]) as i32,
        (c[3] + c[6]) as i32,
        (c[2] + c[7]) as i32,
        (c[1] + c[8]) as i32,
        (c[9] + 2 * c[0] + p) as i32,
    ];
    for d in 0..10 {
        let v = base[d] + adj[d];
        assert!(v >= 0, "negative output bucket at d={d}, h={h:?}, r={r}, s={s}");
        out[d] = v as u32;
    }
    Some(out)
}

fn kap_int_direct(x: u128, width: usize) -> Hist {
    let mut ds = vec![0u8; width];
    let mut v = x;
    for slot in ds.iter_mut() {
        *slot = (v % 10) as u8;
        v /= 10;
    }
    ds.sort_unstable();
    let mut asc: u128 = 0;
    for &d in &ds {
        asc = asc * 10 + d as u128;
    }
    let mut desc: u128 = 0;
    for &d in ds.iter().rev() {
        desc = desc * 10 + d as u128;
    }
    let mut diff = desc - asc;
    let mut out = [0u32; 10];
    for _ in 0..width {
        out[(diff % 10) as usize] += 1;
        diff /= 10;
    }
    out
}

fn hist_of_u128(mut x: u128, width: usize) -> Hist {
    let mut h = [0u32; 10];
    for _ in 0..width {
        h[(x % 10) as usize] += 1;
        x /= 10;
    }
    h
}

fn enumerate_cycles_for_width(n: u32) -> (u64, HashMap<usize, usize>) {
    let m = n / 2;
    let p = n % 2;
    let mut unique_adjs: Vec<[i32; 10]> = Vec::new();
    for r in 1..=9 {
        for s in r..=9 {
            let a = adj_rs(r, s);
            if !unique_adjs.contains(&a) {
                unique_adjs.push(a);
            }
        }
    }

    let mut visited_in_cycle: HashSet<Hist> = HashSet::new();
    let mut cycle_counts: HashMap<usize, usize> = HashMap::new();
    let mut candidates_checked: u64 = 0;

    for c0 in 0..=m {
        let rem1 = m - c0;
        for c9 in 0..=rem1 {
            let rem2 = rem1 - c9;
            for s18 in 0..=rem2 {
                let rem3 = rem2 - s18;
                for s27 in 0..=rem3 {
                    let rem4 = rem3 - s27;
                    for s36 in 0..=rem4 {
                        let s45 = rem4 - s36;
                        if c9 == 0 && s18 == 0 && s27 == 0 && s36 == 0 && s45 == 0 {
                            continue;
                        }
                        let base: [i32; 10] = [
                            c9 as i32,
                            s18 as i32,
                            s27 as i32,
                            s36 as i32,
                            s45 as i32,
                            s45 as i32,
                            s36 as i32,
                            s27 as i32,
                            s18 as i32,
                            (c9 + 2 * c0 + p) as i32,
                        ];
                        for adj in &unique_adjs {
                            let mut h = [0u32; 10];
                            let mut ok = true;
                            for d in 0..10 {
                                let v = base[d] + adj[d];
                                if v < 0 {
                                    ok = false;
                                    break;
                                }
                                h[d] = v as u32;
                            }
                            if !ok {
                                continue;
                            }
                            candidates_checked += 1;
                            if visited_in_cycle.contains(&h) {
                                continue;
                            }
                            let mut trail: Vec<Hist> = Vec::with_capacity(16);
                            let mut cur = h;
                            loop {
                                if visited_in_cycle.contains(&cur) {
                                    break;
                                }
                                if let Some(pos) = trail.iter().position(|&x| x == cur) {
                                    let cyc_len = trail.len() - pos;
                                    for &node in &trail[pos..] {
                                        visited_in_cycle.insert(node);
                                    }
                                    *cycle_counts.entry(cyc_len).or_insert(0) += 1;
                                    break;
                                }
                                trail.push(cur);
                                match kap_step(cur) {
                                    Some(nxt) => cur = nxt,
                                    None => break,
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    (candidates_checked, cycle_counts)
}

fn exact_f5(n: usize) -> usize {
    let mut total = 0usize;
    for &w0 in &[11usize, 13, 13, 15, 15, 17] {
        if n >= w0 {
            let rem = n - w0;
            let mut k = 0;
            while 9 * k <= rem {
                if (rem - 9 * k).is_multiple_of(2) {
                    total += 1;
                }
                k += 1;
            }
        }
    }
    total
}

fn exact_f3(n: usize) -> usize {
    let mut unbal = 0usize;
    if n >= 8 && n.is_multiple_of(2) {
        let m = (n - 8) / 2;
        unbal = (m + 1) * (m + 2) / 2;
    }
    let mut bal = 0usize;
    if n >= 10 {
        let mut k = 0;
        while 10 + 9 * k <= n {
            let rem = n - 10 - 9 * k;
            if rem.is_multiple_of(2) {
                let s = rem / 2;
                let mut m = 0;
                while 3 * m <= s {
                    let rem2 = s - 3 * m;
                    bal += (rem2 + 1) * (rem2 + 2) * (rem2 + 3) / 6;
                    m += 1;
                }
            }
            k += 1;
        }
    }
    unbal + bal
}

/// Verbatim 24-vertex augmented rhombicuboctahedron `graphR` from `proofs/mo-474314.lean`.
const ADJ_LIST_R: [[usize; 7]; 24] = [
    [1, 2, 10, 12, 14, 18, 22],
    [0, 2, 12, 13, 14, 20, 23],
    [0, 1, 18, 20, 21, 22, 23],
    [4, 5, 7, 11, 15, 17, 19],
    [3, 5, 6, 9, 15, 16, 17],
    [3, 4, 6, 7, 8, 9, 11],
    [4, 5, 7, 8, 9, 10, 12],
    [3, 5, 6, 8, 11, 13, 14],
    [5, 6, 7, 10, 12, 13, 14],
    [4, 5, 6, 10, 15, 16, 18],
    [0, 6, 8, 9, 12, 16, 18],
    [3, 5, 7, 13, 17, 19, 20],
    [0, 1, 6, 8, 10, 14, 18],
    [1, 7, 8, 11, 14, 19, 20],
    [0, 1, 7, 8, 12, 13, 20],
    [3, 4, 9, 16, 17, 21, 22],
    [4, 9, 10, 15, 18, 21, 22],
    [3, 4, 11, 15, 19, 21, 23],
    [0, 2, 9, 10, 12, 16, 22],
    [3, 11, 13, 17, 20, 21, 23],
    [1, 2, 11, 13, 14, 19, 23],
    [2, 15, 16, 17, 19, 22, 23],
    [0, 2, 15, 16, 18, 21, 23],
    [1, 2, 17, 19, 20, 21, 22],
];

fn build_graph_r() -> [[bool; 24]; 24] {
    let mut adj = [[false; 24]; 24];
    for (u, nbrs) in ADJ_LIST_R.iter().enumerate() {
        for &v in nbrs {
            adj[u][v] = true;
        }
    }
    adj
}

fn build_graph_g(r: &[[bool; 24]; 24]) -> [[bool; 48]; 48] {
    let mut g = [[false; 48]; 48];
    for u in 0..24 {
        for v in 0..24 {
            if r[u][v] {
                g[u][v] = true;
                g[24 + u][24 + v] = true;
            }
        }
    }
    // Verbatim K_{3,3} bridge between {inl 0, inl 1, inl 2} and {inr 3, inr 4, inr 5}
    for row_u in g.iter_mut().take(3) {
        row_u[27] = true;
        row_u[28] = true;
        row_u[29] = true;
    }
    for row_v in g.iter_mut().skip(27).take(3) {
        row_v[0] = true;
        row_v[1] = true;
        row_v[2] = true;
    }
    g
}

fn max_vertex_disjoint_paths(n: usize, adj: &[Vec<bool>], s: usize, t: usize) -> usize {
    let nn = 2 * n;
    let mut cap = vec![vec![0i32; nn]; nn];
    for v in 0..n {
        cap[2 * v][2 * v + 1] = 1;
        for u in 0..n {
            if adj[v][u] {
                cap[2 * v + 1][2 * u] = 1;
            }
        }
    }
    let src = 2 * s + 1;
    let snk = 2 * t;
    let mut flow = 0usize;
    loop {
        let mut parent = vec![usize::MAX; nn];
        let mut q = VecDeque::new();
        parent[src] = src;
        q.push_back(src);
        while let Some(u) = q.pop_front() {
            if u == snk {
                break;
            }
            for v in 0..nn {
                if parent[v] == usize::MAX && cap[u][v] > 0 {
                    parent[v] = u;
                    q.push_back(v);
                }
            }
        }
        if parent[snk] == usize::MAX {
            break;
        }
        let mut v = snk;
        while v != src {
            let u = parent[v];
            cap[u][v] -= 1;
            cap[v][u] += 1;
            v = u;
        }
        flow += 1;
    }
    flow
}

fn exact_vertex_connectivity(n: usize, adj: &[Vec<bool>]) -> usize {
    let mut kappa = n;
    for s in 0..n {
        for t in (s + 1)..n {
            if !adj[s][t] {
                let f = max_vertex_disjoint_paths(n, adj, s, t);
                if f < kappa {
                    kappa = f;
                }
            }
        }
    }
    kappa
}

fn is_k_colorable_bt(n: usize, adj: &[Vec<bool>], k: usize, v: usize, col: &mut [usize]) -> bool {
    if v == n {
        return true;
    }
    for c in 0..k {
        let mut ok = true;
        for u in 0..v {
            if adj[v][u] && col[u] == c {
                ok = false;
                break;
            }
        }
        if ok {
            col[v] = c;
            if is_k_colorable_bt(n, adj, k, v + 1, col) {
                return true;
            }
        }
    }
    false
}

fn verify_mo474314() -> (usize, usize, usize, usize, usize, bool, bool, bool) {
    let r_arr = build_graph_r();
    let g_arr = build_graph_g(&r_arr);
    let r_vec: Vec<Vec<bool>> = r_arr.iter().map(|row| row.to_vec()).collect();
    let g_vec: Vec<Vec<bool>> = g_arr.iter().map(|row| row.to_vec()).collect();

    let edges_r: usize = (0..24).map(|u| ((u + 1)..24).filter(|&v| r_arr[u][v]).count()).sum();
    let edges_g: usize = (0..48).map(|u| ((u + 1)..48).filter(|&v| g_arr[u][v]).count()).sum();
    let kappa_r = exact_vertex_connectivity(24, &r_vec);
    let kappa_g = exact_vertex_connectivity(48, &g_vec);
    let min_deg_g = (0..48).map(|u| (0..48).filter(|&v| g_arr[u][v]).count()).min().unwrap();

    let mut col3 = vec![0usize; 24];
    let r_3col = is_k_colorable_bt(24, &r_vec, 3, 0, &mut col3);
    let mut col4 = vec![0usize; 24];
    let r_4col = is_k_colorable_bt(24, &r_vec, 4, 0, &mut col4);

    // Verify K_6 on {inl 0, inl 1, inl 2, inr 3, inr 4, inr 5}
    let k6 = [0usize, 1, 2, 27, 28, 29];
    let mut has_k6 = true;
    for i in 0..6 {
        for j in (i + 1)..6 {
            if !g_arr[k6[i]][k6[j]] {
                has_k6 = false;
            }
        }
    }
    (edges_r, edges_g, kappa_r, kappa_g, min_deg_g, r_3col, r_4col, has_k6)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let max_n: u32 = args
        .iter()
        .position(|a| a == "--max-n")
        .and_then(|i| args.get(i + 1))
        .and_then(|s| s.parse().ok())
        .unwrap_or(32);
    let out_path: Option<String> = args
        .iter()
        .position(|a| a == "--out")
        .and_then(|i| args.get(i + 1))
        .cloned();

    // 1. Differential test: kap_step vs direct integer Kaprekar on 100,000 numbers
    let mut rng: u64 = 0x5EED_CAFE_BABE_2026;
    let mut diff_tested: u64 = 0;
    let mut diff_mismatches: u64 = 0;
    for width in 2usize..=18 {
        let mut pow10: u128 = 1;
        for _ in 0..width {
            pow10 *= 10;
        }
        let samples = if width <= 17 { 6000 } else { 4000 };
        for _ in 0..samples {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            let x = (rng as u128) % pow10;
            let h = hist_of_u128(x, width);
            let direct = kap_int_direct(x, width);
            let direct_sum: u32 = direct.iter().sum();
            let direct_is_zero = direct[0] == direct_sum;
            let direct_is_width_drop = direct[0] == 1 && direct[9] == width as u32 - 1;
            match kap_step(h) {
                None => {
                    if !direct_is_zero && !direct_is_width_drop {
                        diff_mismatches += 1;
                    }
                }
                Some(got) => {
                    if got != direct {
                        diff_mismatches += 1;
                    }
                }
            }
            diff_tested += 1;
        }
    }
    assert_eq!(diff_mismatches, 0, "Differential mismatch between kap_step and kap_int_direct!");

    // 2. Exhaustive Kaprekar cycle census n = 1..max_n
    let mut total_candidates: u64 = 0;
    let mut a164735_seq: Vec<usize> = Vec::new();
    let mut a164736_seq: Vec<usize> = Vec::new();
    let mut four_seq: Vec<usize> = Vec::new();
    let mut six_seq: Vec<usize> = Vec::new();
    let mut seven_seq: Vec<usize> = Vec::new();
    let mut all_f3_exact = true;
    let mut all_f5_exact = true;
    let mut all_l4_exact = true;
    let mut all_l6_zero = true;
    let mut all_l7_exact = true;

    for n in 1..=max_n {
        let (cands, counts) = enumerate_cycles_for_width(n);
        total_candidates += cands;
        let c3 = *counts.get(&3).unwrap_or(&0);
        let c4 = *counts.get(&4).unwrap_or(&0);
        let c5 = *counts.get(&5).unwrap_or(&0);
        let c6 = *counts.get(&6).unwrap_or(&0);
        let c7 = *counts.get(&7).unwrap_or(&0);
        if c3 != exact_f3(n as usize) {
            all_f3_exact = false;
        }
        if c5 != exact_f5(n as usize) {
            all_f5_exact = false;
        }
        let exp_c4 = if n == 5 { 2 } else { 0 };
        if c4 != exp_c4 {
            all_l4_exact = false;
        }
        if c6 != 0 {
            all_l6_zero = false;
        }
        let exp_c7 = if n >= 6 && n % 2 == 0 { 1 } else { 0 };
        if c7 != exp_c7 {
            all_l7_exact = false;
        }
        a164735_seq.push(c3);
        a164736_seq.push(c5);
        four_seq.push(c4);
        six_seq.push(c6);
        seven_seq.push(c7);
    }

    assert!(all_f3_exact, "A164735 mismatch!");
    assert!(all_f5_exact, "A164736 mismatch!");
    assert!(all_l4_exact, "4-cycle mismatch!");
    assert!(all_l6_zero, "6-cycle nonzero!");
    assert!(all_l7_exact, "7-cycle mismatch!");

    // 3. Mo474314 exact graph verification
    let (edges_r, edges_g, kappa_r, kappa_g, min_deg_g, r_3col, r_4col, has_k6) = verify_mo474314();
    assert_eq!(edges_r, 84);
    assert_eq!(edges_g, 177);
    assert_eq!(kappa_r, 7);
    assert_eq!(kappa_g, 3);
    assert_eq!(min_deg_g, 7);
    assert!(!r_3col);
    assert!(r_4col);
    assert!(has_k6);

    let json = format!(
        "{{\n  \"oracle\": \"safe-rust-no-unsafe-zero-deps\",\n  \"max_width_exhausted\": {max_n},\n  \"differential_int_samples\": {diff_tested},\n  \"differential_mismatches\": {diff_mismatches},\n  \"total_output_candidates_checked\": {total_candidates},\n  \"a164735_exact_match\": {all_f3_exact},\n  \"a164736_exact_match\": {all_f5_exact},\n  \"four_cycles_exact_match\": {all_l4_exact},\n  \"six_cycles_all_zero\": {all_l6_zero},\n  \"seven_cycles_exact_match\": {all_l7_exact},\n  \"a164735_counts_1_to_{max_n}\": {a164735_seq:?},\n  \"a164736_counts_1_to_{max_n}\": {a164736_seq:?},\n  \"seven_cycle_counts_1_to_{max_n}\": {seven_seq:?},\n  \"mo474314\": {{\n    \"edges_graphR\": {edges_r},\n    \"edges_graphG\": {edges_g},\n    \"kappa_graphR\": {kappa_r},\n    \"kappa_graphG\": {kappa_g},\n    \"min_deg_graphG\": {min_deg_g},\n    \"graphR_3_colorable\": {r_3col},\n    \"graphR_4_colorable\": {r_4col},\n    \"graphG_has_K6\": {has_k6}\n  }}\n}}\n"
    );
    if let Some(p) = out_path {
        let mut f = File::create(&p).expect("create output json");
        f.write_all(json.as_bytes()).expect("write output json");
    }
    println!("{json}");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_canonical_kaprekar_cycles() {
        assert_eq!(kap_step(hist_of_u128(495, 3)), Some(hist_of_u128(495, 3)));
        assert_eq!(kap_step(hist_of_u128(6174, 4)), Some(hist_of_u128(6174, 4)));
        let (_, c11) = enumerate_cycles_for_width(11);
        assert_eq!(*c11.get(&5).unwrap_or(&0), 1);
        let (_, c13) = enumerate_cycles_for_width(13);
        assert_eq!(*c13.get(&5).unwrap_or(&0), 3);
        let (_, c10) = enumerate_cycles_for_width(10);
        assert_eq!(*c10.get(&3).unwrap_or(&0), 4);
    }

    #[test]
    fn test_mo474314_collapse() {
        let (er, eg, kr, kg, mdg, r3, r4, k6) = verify_mo474314();
        assert_eq!((er, eg, kr, kg, mdg, r3, r4, k6), (84, 177, 7, 3, 7, false, true, true));
    }
}
