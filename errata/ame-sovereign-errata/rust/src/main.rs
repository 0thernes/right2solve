// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
#![forbid(unsafe_code)]
#![deny(warnings)]

use lts_errata_ame_sovereign::*;
use std::fs;
use std::path::Path;

fn main() {
    let c4_ok = verify_c4_eigenvector();
    let phase: Vec<(usize, f64)> = (2..=20)
        .map(|n| (n, cycle_min_nontrivial_real_part(n)))
        .collect();
    let phase_ok = phase[0].1 > 0.0
        && phase[1].1 > 0.0
        && phase[2].1.abs() < 1e-12
        && phase[3..].iter().all(|&(_, r)| r < 0.0);

    let f2_21 = (count_sym2_mod(2, 1, 0), count_sym2_mod(2, 1, 1));
    let f2_33 = (count_sym3_mod(2, 3, 0), count_sym3_mod(2, 3, 1));
    let f3_31 = (count_sym3_mod(3, 1, 0), count_sym3_mod(3, 1, 1));
    let f5_22 = (count_sym2_mod(5, 2, 0), count_sym2_mod(5, 2, 1));
    let primes_3mod4: Vec<(u64, u64, u64)> = [3u64, 7, 11, 19, 23, 31, 43, 47]
        .iter()
        .map(|&p| (p, count_sym2_mod(p, 1, 0), count_sym2_mod(p, 1, 1)))
        .collect();
    let mo298064_ok = f2_21 == (1, 2)
        && f2_33 == (12, 16)
        && f3_31 == (8, 9)
        && f5_22 == (16, 21)
        && primes_3mod4.iter().all(|&(p, s0, s1)| s0 == 0 && s1 == p + 1);

    let census = run_a357127_census(5000);
    let a357_ok = census.conj1_failures == 0
        && census.sum_id_failures == 0
        && census.gcd_obstruction_formula_failures == 0
        && census.conj2_nontrivial_counterexamples.first() == Some(&(35, 61, 97, 1261));

    let (d1, d2) = compute_mo217457_dets(9);
    let mo217457_ok = d1[0] == Rat::from_int(1)
        && d1[1] == Rat::from_int(16)
        && d1[2] == Rat::from_int(10)
        && d1[3] == Rat::from_int(1)
        && d1[4] == Rat::from_int(16)
        && d2[0] == Rat::from_int(-7)
        && d2[1] == Rat::from_int(-1);

    let (w5_cuts, w5_paulis, w5_ok) = verify_w5_ame6();

    let witness = "def c : Char := '«' -- » /-\nLIVE_TOKEN\n-- -/\n";
    let lexer_ok = !naive_strip(witness).contains("LIVE_TOKEN")
        && char_aware_strip(witness).contains("LIVE_TOKEN");

    let all_passed = c4_ok && phase_ok && mo298064_ok && a357_ok && mo217457_ok && w5_ok && lexer_ok;

    let phase_json: Vec<String> = phase
        .iter()
        .map(|(n, r)| format!("    {{\"n\": {}, \"min_nontrivial_re\": {:.12}}}", n, r))
        .collect();
    let primes_json: Vec<String> = primes_3mod4
        .iter()
        .map(|(p, s0, s1)| format!("    {{\"p\": {}, \"S0\": {}, \"S1\": {}}}", p, s0, s1))
        .collect();
    let ce_json: Vec<String> = census
        .conj2_nontrivial_counterexamples
        .iter()
        .take(15)
        .map(|(n, m, p, g)| {
            format!(
                "    {{\"n\": {}, \"m\": {}, \"a\": {}, \"gcd\": {}, \"factor\": {}}}",
                n,
                m,
                p,
                g,
                g / p
            )
        })
        .collect();

    let json = format!(
        "{{\n  \"engine\": \"rust-safe-forbid-unsafe\",\n  \"c4_eigenvector_ok\": {},\n  \"phase_transition_ok\": {},\n  \"cycle_phase_spectrum\": [\n{}\n  ],\n  \"mo298064_ok\": {},\n  \"primes_3mod4_m2_t1\": [\n{}\n  ],\n  \"a357127_census_limit\": {},\n  \"a357127_conj1_checked\": {},\n  \"a357127_conj1_failures\": {},\n  \"a357127_nontrivial_pairs\": {},\n  \"a357127_conj2_counterexample_count\": {},\n  \"a357127_first_counterexamples\": [\n{}\n  ],\n  \"mo217457_ok\": {},\n  \"w5_ame6_cuts_ok\": {},\n  \"w5_ame6_paulis_ok\": {},\n  \"lexer_soundness_ok\": {},\n  \"all_passed\": {}\n}}\n",
        c4_ok,
        phase_ok,
        phase_json.join(",\n"),
        mo298064_ok,
        primes_json.join(",\n"),
        census.limit,
        census.conj1_checked,
        census.conj1_failures,
        census.nontrivial_pairs,
        census.conj2_nontrivial_counterexamples.len(),
        ce_json.join(",\n"),
        mo217457_ok,
        w5_cuts,
        w5_paulis,
        lexer_ok,
        all_passed
    );

    let out_path = if Path::new("results").exists() {
        "results/rust_oracle_report.json"
    } else {
        "../results/rust_oracle_report.json"
    };
    let _ = fs::write(out_path, &json);
    println!(
        "{{\"engine\":\"rust-safe\",\"a357127_limit\":{},\"conj2_counterexamples\":{},\"w5_cuts\":{},\"w5_paulis\":{},\"all_passed\":{}}}",
        census.limit,
        census.conj2_nontrivial_counterexamples.len(),
        w5_cuts,
        w5_paulis,
        all_passed
    );
    if !all_passed {
        std::process::exit(1);
    }
}
