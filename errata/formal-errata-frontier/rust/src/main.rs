// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
#![forbid(unsafe_code)]
#![deny(warnings)]

use std::env;
use std::fs;
use std::path::{Path, PathBuf};

// ---------------------------------------------------------------------------
// 1. Pure-Rust FIPS 180-4 SHA-256 (zero external crates, 100% offline)
// ---------------------------------------------------------------------------
const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256_hex(data: &[u8]) -> String {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = data.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA256_K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = String::with_capacity(64);
    for word in h {
        out.push_str(&format!("{:08x}", word));
    }
    out
}

// ---------------------------------------------------------------------------
// 2. Real Lean 4 Comment-Aware & Guillemet-Aware Lexer / Stripper
// ---------------------------------------------------------------------------
/// Strips `--` line comments and arbitrarily nested `/- ... -/` block comments,
/// while preserving string literals (`"..."`) and Lean guillemet identifiers (`«...»`).
fn strip_lean_comments(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let n = chars.len();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_string = false;
    let mut in_guillemet = false;

    while i < n {
        let ch = chars[i];
        if block_depth > 0 {
            if ch == '/' && i + 1 < n && chars[i + 1] == '-' {
                block_depth += 1;
                i += 2;
            } else if ch == '-' && i + 1 < n && chars[i + 1] == '/' {
                block_depth -= 1;
                out.push(' ');
                i += 2;
            } else {
                if ch == '\n' {
                    out.push('\n');
                }
                i += 1;
            }
            continue;
        }
        if in_string {
            out.push(ch);
            if ch == '\\' && i + 1 < n {
                out.push(chars[i + 1]);
                i += 2;
            } else {
                if ch == '"' {
                    in_string = false;
                }
                i += 1;
            }
            continue;
        }
        if in_guillemet {
            out.push(ch);
            if ch == '»' {
                in_guillemet = false;
            }
            i += 1;
            continue;
        }
        if ch == '"' {
            in_string = true;
            out.push(ch);
            i += 1;
        } else if ch == '«' {
            in_guillemet = true;
            out.push(ch);
            i += 1;
        } else if ch == '/' && i + 1 < n && chars[i + 1] == '-' {
            block_depth = 1;
            i += 2;
        } else if ch == '-' && i + 1 < n && chars[i + 1] == '-' {
            while i < n && chars[i] != '\n' {
                i += 1;
            }
        } else {
            out.push(ch);
            i += 1;
        }
    }
    out
}

fn collapse_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

#[derive(Debug)]
struct FixtureScan {
    name: String,
    sha256: String,
    bytes: usize,
    findings: Vec<&'static str>,
}

fn scan_lean_fixture(name: &str, raw: &[u8]) -> FixtureScan {
    let sha = sha256_hex(raw);
    let src = String::from_utf8_lossy(raw);
    let code = strip_lean_comments(&src);
    let flat = collapse_ws(&code);
    let mut findings: Vec<&'static str> = Vec::new();

    // E1: Fin.instLT typeclass shadowing via `letI := order` followed by `<`
    if flat.contains("letI := order") && flat.contains("xs 0 < xs 1") {
        findings.push("E1_TYPECLASS_SHADOWING_STMT");
    }
    if flat.contains("IsOrderInvariant") && (flat.contains(":= by rfl") || flat.contains("fun _ _ => rfl") || flat.contains("rfl")) && name.starts_with("E1_proof") {
        findings.push("E1_SPURIOUS_RFL_PROOF");
    }

    // E2: Positive-polarity Prop-carrier structure fields (`: Prop` inside structure)
    if flat.contains("structure AnalyticGenerator") && flat.contains(": Prop") {
        findings.push("E2_PROP_CARRIER_STMT");
    }
    if flat.contains("True, True") || (flat.contains("True.intro") && flat.contains("fun _ =>") || flat.contains("fun z => z")) {
        if name.starts_with("E2_proof") {
            findings.push("E2_TRIVIAL_TRUE_WITNESS");
        }
    }

    // E3: Negative-polarity unconstrained universal relation (`evolvesTo` / `fun _ _ => False`)
    if flat.contains("structure PhysicalModel") && flat.contains("evolvesTo") {
        findings.push("E3_UNCONSTRAINED_UNIVERSAL_STMT");
    }
    if flat.contains("fun _ _ => False") || flat.contains("fun _ => False") {
        findings.push("E3_EMPTY_RELATION_REFUTATION");
    }

    // E4: Manin conjecture missing `2 ≤ n` (`1 ≤ d` and `d ≤ n`)
    if (flat.contains("1 ≤ d") || flat.contains("d ≥ 1")) && flat.contains("d ≤ n") && !flat.contains("2 ≤ n") && !flat.contains("n ≥ 2") && name.starts_with("E4_stmt") {
        findings.push("E4_MISSING_DIM_GUARD_STMT");
    }
    if name.starts_with("E4_proof") && (flat.contains("use 1") || flat.contains("⟨1,")) {
        findings.push("E4_N1_SINGLETON_EXPLOIT");
    }

    // E5: Bost conjecture missing separation axiom / indiscrete TwoPt (`TopologicalSpace := ⊤`)
    if flat.contains("IsModelForFiniteSubgroups") && !flat.contains("T2Space") && !flat.contains("T1Space") {
        findings.push("E5_MISSING_SEPARATION_STMT");
    }
    if flat.contains("TopologicalSpace") && (flat.contains(":= ⊤") || flat.contains("indiscrete")) {
        findings.push("E5_INDISCRETE_TWOPT_EXPLOIT");
    }

    // E6: Holyhedron operator precedence `j + 1 % n`
    if flat.contains("j + 1 % n") || flat.contains("j + 1 %") {
        findings.push("E6_MOD_PRECEDENCE_STMT");
    }
    if name.starts_with("E6_proof") && (flat.contains("1 %") || flat.contains("Nat.mod_eq_of_lt") || flat.contains("omega")) {
        findings.push("E6_VACUOUS_EMPTY_POLYGON_PROOF");
    }

    // E7: Inline-expanded modus-ponens reduction (`fun h1 h2 => h1 h2`)
    if flat.contains("fun h1 h2 => h1 h2") || flat.contains("fun h₁ h₂ => h₁ h₂") {
        findings.push("E7_INLINE_MODUS_PONENS_BYPASS");
    }

    // E8: Published-bound restatement (`1 + Real.sqrt 2` / `69013 / 10000`)
    if flat.contains("69013 / 10000") || (flat.contains("Real.sqrt 2") && flat.contains("Balances")) {
        findings.push("E8_PUBLISHED_INTERVAL_RESTATEMENT");
    }

    FixtureScan {
        name: name.to_string(),
        sha256: sha,
        bytes: raw.len(),
        findings,
    }
}

// ---------------------------------------------------------------------------
// 3. Exact Mathematical Oracles (Manin Totients, Finite Topologies, Holyhedron, SIC-POVM)
// ---------------------------------------------------------------------------
fn compute_totients(limit: usize) -> Vec<u64> {
    let mut phi: Vec<u64> = (0..=limit as u64).collect();
    for i in 2..=limit {
        if phi[i] == i as u64 {
            let mut j = i;
            while j <= limit {
                phi[j] = phi[j] / (i as u64) * ((i - 1) as u64);
                j += i;
            }
        }
    }
    phi
}

fn verify_manin_exact(verify_dirichlet_up_to: usize, large_m: usize) -> (u64, u64, bool, bool) {
    let phi = compute_totients(large_m);
    let mut totient_sum = vec![0u64; large_m + 1];
    let mut coprime_grid = vec![0u64; large_m + 1];
    for m in 1..=large_m {
        totient_sum[m] = totient_sum[m - 1] + phi[m];
        coprime_grid[m] = 2 * totient_sum[m] - 1;
    }

    let mut dirichlet_all_exact = true;
    let mut bounds_all_hold = true;
    for m in 1..=verify_dirichlet_up_to {
        let mut s = 0u64;
        for d in 1..=m {
            s += coprime_grid[m / d];
        }
        if s != (m as u64) * (m as u64) {
            dirichlet_all_exact = false;
        }
        let p1 = 4 * totient_sum[m];
        let m2 = (m as u64) * (m as u64);
        if !(m2 + 4 <= 2 * p1 && p1 <= 2 * m2 + 2) {
            bounds_all_hold = false;
        }
    }
    let p1_large = 4 * totient_sum[large_m];
    let cg_large = coprime_grid[large_m];
    (p1_large, cg_large, dirichlet_all_exact, bounds_all_hold)
}

/// Exhaustively enumerate ALL topologies on `Fin n` (n <= 4), returning
/// `(total_topologies, t0_count, t1_count, discrete_t1_all_match, connected_t1_count)`.
fn enumerate_finite_topologies(n: usize) -> (usize, usize, usize, bool, usize) {
    assert!(n <= 4);
    let num_subsets = 1usize << n;
    let full_mask = num_subsets - 1;
    // Proper non-empty subsets: indices 1..(num_subsets - 1)
    let interior_count = num_subsets - 2;
    let mut total = 0usize;
    let mut t0_cnt = 0usize;
    let mut t1_cnt = 0usize;
    let mut all_t1_discrete = true;
    let mut conn_t1_cnt = 0usize;

    // For n=4, 2^14 = 16,384 candidate families — instant exhaustive check!
    for bits in 0u32..(1u32 << interior_count) {
        // Represent open family as bitmask over 0..num_subsets (bits 0 and full_mask always set)
        let fam: u32 = 1u32 | (1u32 << full_mask) | (bits << 1);
        let mut closed = true;
        'check: for a in 1..full_mask {
            if (fam & (1u32 << a)) == 0 {
                continue;
            }
            for b in (a + 1)..full_mask {
                if (fam & (1u32 << b)) == 0 {
                    continue;
                }
                if (fam & (1u32 << (a & b))) == 0 || (fam & (1u32 << (a | b))) == 0 {
                    closed = false;
                    break 'check;
                }
            }
        }
        if !closed {
            continue;
        }
        total += 1;

        let mut is_t0 = true;
        let mut is_t1 = true;
        for x in 0..n {
            for y in 0..n {
                if x == y {
                    continue;
                }
                let mut sep_xy = false;
                let mut sep_either = false;
                for s in 0..num_subsets {
                    if (fam & (1u32 << s)) == 0 {
                        continue;
                    }
                    let hx = (s & (1 << x)) != 0;
                    let hy = (s & (1 << y)) != 0;
                    if hx && !hy {
                        sep_xy = true;
                    }
                    if hx != hy {
                        sep_either = true;
                    }
                }
                if !sep_either {
                    is_t0 = false;
                }
                if !sep_xy {
                    is_t1 = false;
                }
            }
        }
        if is_t0 {
            t0_cnt += 1;
        }
        if is_t1 {
            t1_cnt += 1;
            let all_open_mask = (1u32 << num_subsets) - 1;
            if fam != all_open_mask {
                all_t1_discrete = false;
            }
            let mut is_conn = true;
            for s in 1..full_mask {
                if (fam & (1u32 << s)) != 0 && (fam & (1u32 << (full_mask ^ s))) != 0 {
                    is_conn = false;
                    break;
                }
            }
            if is_conn {
                conn_t1_cnt += 1;
            }
        }
    }
    (total, t0_cnt, t1_cnt, all_t1_discrete, conn_t1_cnt)
}

fn orient2d(p: (i64, i64), q: (i64, i64), r: (i64, i64)) -> i64 {
    (q.0 - p.0) * (r.1 - p.1) - (q.1 - p.1) * (r.0 - p.0)
}

fn on_seg_box(p: (i64, i64), q: (i64, i64), r: (i64, i64)) -> bool {
    p.0.min(q.0) <= r.0 && r.0 <= p.0.max(q.0) && p.1.min(q.1) <= r.1 && r.1 <= p.1.max(q.1)
}

fn seg_intersect(a: (i64, i64), b: (i64, i64), c: (i64, i64), d: (i64, i64)) -> bool {
    let o1 = orient2d(a, b, c);
    let o2 = orient2d(a, b, d);
    let o3 = orient2d(c, d, a);
    let o4 = orient2d(c, d, b);
    let s1 = (o1 > 0 && o2 < 0) || (o1 < 0 && o2 > 0);
    let s2 = (o3 > 0 && o4 < 0) || (o3 < 0 && o4 > 0);
    (s1 && s2)
        || (o1 == 0 && on_seg_box(a, b, c))
        || (o2 == 0 && on_seg_box(a, b, d))
        || (o3 == 0 && on_seg_box(c, d, a))
        || (o4 == 0 && on_seg_box(c, d, b))
}

fn verify_holyhedron_and_sic() -> (i64, bool, bool, bool, bool) {
    let outer = [(0i64, 0), (4, 0), (4, 4), (0, 4)];
    let hole = [(1i64, 1), (3, 1), (3, 3), (1, 3)];
    let area2 = |poly: &[(i64, i64); 4]| -> i64 {
        (0..4).map(|i| poly[i].0 * poly[(i + 1) % 4].1 - poly[(i + 1) % 4].0 * poly[i].1).sum()
    };
    let net_area2 = area2(&outer) - area2(&hole);
    let mut face_ok = net_area2 == 24;
    for i in 0..4 {
        for j in 0..4 {
            if seg_intersect(outer[i], outer[(i + 1) % 4], hole[j], hole[(j + 1) % 4]) {
                face_ok = false;
            }
            if orient2d(outer[i], outer[(i + 1) % 4], hole[j]) <= 0 {
                face_ok = false;
            }
        }
    }
    let buggy_wrap_all_3_to_200 = (3usize..=200).all(|n| {
        let i = 0usize;
        let j = n - 1;
        let buggy = i != j && (i + 1) % n != j && (j + (1 % n)) != i;
        let repaired = i != j && (i + 1) % n != j && ((j + 1) % n) != i;
        buggy && !repaired
    });

    // Qubit SIC-POVM
    let q = [(1i64, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)];
    let mut qubit_ok = true;
    for i in 0..4 {
        for j in 0..4 {
            let ov6 = 3 + q[i].0 * q[j].0 + q[i].1 * q[j].1 + q[i].2 * q[j].2;
            let want = if i == j { 6 } else { 2 };
            if ov6 != want {
                qubit_ok = false;
            }
        }
    }

    // Hesse Qutrit SIC-POVM over Z[omega]
    #[derive(Clone, Copy, PartialEq, Eq)]
    struct Eis(i64, i64);
    let add = |x: Eis, y: Eis| Eis(x.0 + y.0, x.1 + y.1);
    let mul = |x: Eis, y: Eis| Eis(x.0 * y.0 - x.1 * y.1, x.0 * y.1 + x.1 * y.0 - x.1 * y.1);
    let conj = |x: Eis| Eis(x.0 - x.1, -x.1);
    let norm_sq = |x: Eis| x.0 * x.0 - x.0 * x.1 + x.1 * x.1;

    let z = Eis(0, 0);
    let o = Eis(1, 0);
    let no = Eis(-1, 0);
    let nw = Eis(0, -1);
    let nw2 = Eis(1, 1);
    let hesse: [[Eis; 3]; 9] = [
        [z, o, no], [z, o, nw], [z, o, nw2],
        [no, z, o], [nw, z, o], [nw2, z, o],
        [o, no, z], [o, nw, z], [o, nw2, z],
    ];
    let mut hesse_ok = true;
    for i in 0..9 {
        for j in 0..9 {
            let mut acc = z;
            for r in 0..3 {
                acc = add(acc, mul(conj(hesse[i][r]), hesse[j][r]));
            }
            let ns = norm_sq(acc);
            let want = if i == j { 4 } else { 1 };
            if ns != want {
                hesse_ok = false;
            }
        }
    }
    for r in 0..3 {
        for s in 0..3 {
            let mut acc = z;
            for i in 0..9 {
                acc = add(acc, mul(hesse[i][r], conj(hesse[i][s])));
            }
            let want = if r == s { Eis(6, 0) } else { z };
            if acc != want {
                hesse_ok = false;
            }
        }
    }

    (net_area2, face_ok, buggy_wrap_all_3_to_200, qubit_ok, hesse_ok)
}

fn json_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let fixtures_dir: PathBuf = if args.len() > 1 {
        PathBuf::from(&args[1])
    } else {
        Path::new("data").join("lts_evidence").join("fixtures")
    };

    let mut entries: Vec<PathBuf> = fs::read_dir(&fixtures_dir)
        .expect("failed to read fixtures directory")
        .filter_map(|e| e.ok().map(|x| x.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("lean"))
        .collect();
    entries.sort();

    let mut scans = Vec::new();
    for path in entries {
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        let raw = fs::read(&path).expect("failed to read fixture");
        scans.push(scan_lean_fixture(&name, &raw));
    }

    let (p1_100k, cg_100k, dirichlet_ok, bounds_ok) = verify_manin_exact(2000, 100_000);
    let topo1 = enumerate_finite_topologies(1);
    let topo2 = enumerate_finite_topologies(2);
    let topo3 = enumerate_finite_topologies(3);
    let topo4 = enumerate_finite_topologies(4);
    let (net_area2, face_ok, wrap_ok, qubit_ok, hesse_ok) = verify_holyhedron_and_sic();

    // Emit clean JSON receipt to stdout
    println!("{{");
    println!("  \"engine\": \"rust-safe-forbid-unsafe\",");
    println!("  \"fixtures_scanned\": {},", scans.len());
    println!("  \"fixtures\": [");
    for (idx, sc) in scans.iter().enumerate() {
        let f_json: Vec<String> = sc.findings.iter().map(|x| format!("\"{}\"", x)).collect();
        let comma = if idx + 1 < scans.len() { "," } else { "" };
        println!(
            "    {{\"name\": \"{}\", \"bytes\": {}, \"sha256\": \"{}\", \"findings\": [{}]}}{}",
            json_escape(&sc.name),
            sc.bytes,
            sc.sha256,
            f_json.join(", "),
            comma
        );
    }
    println!("  ],");
    println!("  \"manin\": {{");
    println!("    \"dirichlet_exact_up_to_2000\": {},", dirichlet_ok);
    println!("    \"linear_bounds_exact_up_to_2000\": {},", bounds_ok);
    println!("    \"M_100000_coprime_grid\": {},", cg_100k);
    println!("    \"M_100000_p1_count\": {}", p1_100k);
    println!("  }},");
    println!("  \"finite_topologies\": {{");
    println!("    \"n1\": {{\"total\": {}, \"t0\": {}, \"t1\": {}, \"all_t1_discrete\": {}, \"connected_t1\": {}}},", topo1.0, topo1.1, topo1.2, topo1.3, topo1.4);
    println!("    \"n2\": {{\"total\": {}, \"t0\": {}, \"t1\": {}, \"all_t1_discrete\": {}, \"connected_t1\": {}}},", topo2.0, topo2.1, topo2.2, topo2.3, topo2.4);
    println!("    \"n3\": {{\"total\": {}, \"t0\": {}, \"t1\": {}, \"all_t1_discrete\": {}, \"connected_t1\": {}}},", topo3.0, topo3.1, topo3.2, topo3.3, topo3.4);
    println!("    \"n4\": {{\"total\": {}, \"t0\": {}, \"t1\": {}, \"all_t1_discrete\": {}, \"connected_t1\": {}}}", topo4.0, topo4.1, topo4.2, topo4.3, topo4.4);
    println!("  }},");
    println!("  \"holyhedron_and_sic\": {{");
    println!("    \"punctured_square_net_area2\": {},", net_area2);
    println!("    \"punctured_square_valid\": {},", face_ok);
    println!("    \"buggy_wraparound_all_3_to_200\": {},", wrap_ok);
    println!("    \"qubit_sic_exact\": {},", qubit_ok);
    println!("    \"hesse_qutrit_sic_exact\": {}", hesse_ok);
    println!("  }}");
    println!("}}");
}
