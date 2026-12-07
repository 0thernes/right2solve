// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Independent Zig verification oracle: D_1..D_25, S_4 16^m tower, SL(2,3) 1824=1824, Skewes pi(n).

const std = @import("std");

const Dih = struct {
    r: usize,
    f: bool,
};

fn dihMul(n: usize, a: Dih, b: Dih) Dih {
    const r = if (!a.f) (a.r + b.r) % n else (a.r + n - (b.r % n)) % n;
    return .{ .r = r, .f = a.f != b.f };
}

fn dihHHBrute(n: usize) usize {
    var total: usize = 0;
    const order = 2 * n;
    for (0..order) |i| {
        const x3 = Dih{ .r = i % n, .f = i >= n };
        var deg: usize = 0;
        for (0..order) |j| {
            const x1 = Dih{ .r = j % n, .f = j >= n };
            const ab = dihMul(n, x1, x3);
            const ba = dihMul(n, x3, x1);
            if (ab.r == ba.r and ab.f == ba.f) deg += 1;
        }
        total += deg * deg;
    }
    return total;
}

fn dihHHFormula(n: usize) usize {
    return if (n % 2 == 1) n * n * n + 3 * n * n + 4 * n else n * n * n + 6 * n * n + 16 * n;
}

const Perm4 = [4]u8;

fn perm4Mul(a: Perm4, b: Perm4) Perm4 {
    return .{ a[b[0]], a[b[1]], a[b[2]], a[b[3]] };
}

fn perm4Inv(a: Perm4) Perm4 {
    var out: Perm4 = .{ 0, 0, 0, 0 };
    for (0..4) |i| out[a[i]] = @intCast(i);
    return out;
}

fn perm4Eq(a: Perm4, b: Perm4) bool {
    return a[0] == b[0] and a[1] == b[1] and a[2] == b[2] and a[3] == b[3];
}

fn perm4Qconj(x: Perm4, y: Perm4) Perm4 {
    return perm4Mul(perm4Mul(perm4Inv(y), x), y);
}

fn perm4Qconji(x: Perm4, y: Perm4) Perm4 {
    return perm4Mul(perm4Mul(y, x), perm4Inv(y));
}

fn genS4() [24]Perm4 {
    var res: [24]Perm4 = undefined;
    var idx: usize = 0;
    for (0..4) |a| {
        for (0..4) |b| {
            if (b == a) continue;
            for (0..4) |c| {
                if (c == a or c == b) continue;
                const d = 6 - a - b - c;
                res[idx] = .{ @intCast(a), @intCast(b), @intCast(c), @intCast(d) };
                idx += 1;
            }
        }
    }
    return res;
}

const SL2 = [4]u8;

fn sl2Mul(x: SL2, y: SL2) SL2 {
    return .{
        (x[0] * y[0] + x[1] * y[2]) % 3,
        (x[0] * y[1] + x[1] * y[3]) % 3,
        (x[2] * y[0] + x[3] * y[2]) % 3,
        (x[2] * y[1] + x[3] * y[3]) % 3,
    };
}

fn sl2Eq(a: SL2, b: SL2) bool {
    return a[0] == b[0] and a[1] == b[1] and a[2] == b[2] and a[3] == b[3];
}

fn genSL23() [24]SL2 {
    var res: [24]SL2 = undefined;
    var idx: usize = 0;
    for (0..3) |a| {
        for (0..3) |b| {
            for (0..3) |c| {
                for (0..3) |d| {
                    const det = (a * d + 3 - (b * c) % 3) % 3;
                    if (det == 1) {
                        res[idx] = .{ @intCast(a), @intCast(b), @intCast(c), @intCast(d) };
                        idx += 1;
                    }
                }
            }
        }
    }
    return res;
}

fn isPrime(n: usize) bool {
    if (n < 2) return false;
    var d: usize = 2;
    while (d * d <= n) : (d += 1) {
        if (n % d == 0) return false;
    }
    return true;
}

pub fn main(init: std.process.Init) !void {
    // 1. D_1..D_25 exact verification
    var d3_to_d9: [7]usize = undefined;
    for (1..26) |n| {
        const bf = dihHHBrute(n);
        const fm = dihHHFormula(n);
        if (bf != fm) return error.DihedralMismatch;
        if (n >= 3 and n <= 9) d3_to_d9[n - 3] = bf;
    }

    // 2. S_4 exhaustive 576-pair clasp check + L_0..L_4 tower
    const s4 = genS4();
    var mult_table: [24][24]u64 = undefined;
    var wing_m1: usize = 0;
    var wing_m4: usize = 0;
    var wing_bad: usize = 0;

    for (0..24) |idx7| {
        for (0..24) |idx8| {
            // Check if x7 and x8 are conjugate in S_4
            var is_conj = false;
            for (0..24) |ig| {
                if (perm4Eq(perm4Qconj(s4[idx7], s4[ig]), s4[idx8])) {
                    is_conj = true;
                    break;
                }
            }
            if (!is_conj) {
                mult_table[idx7][idx8] = 0;
                continue;
            }
            const x7 = s4[idx7];
            const x8 = s4[idx8];
            const x9 = perm4Qconj(x8, x7);
            const x10 = perm4Qconji(x7, x9);
            const x11 = perm4Qconj(x9, x10);
            const x12 = perm4Qconji(x10, x11);
            const u = perm4Qconj(x11, x12);
            const v = perm4Qconji(x12, u);
            const t = perm4Mul(perm4Inv(v), u);

            var p_list: [24]Perm4 = undefined;
            var q_list: [24]Perm4 = undefined;
            var mcnt: usize = 0;
            for (0..24) |ia| {
                const alpha = s4[ia];
                const rhs = perm4Mul(perm4Mul(perm4Mul(perm4Mul(perm4Inv(t), perm4Inv(alpha)), t), alpha), t);
                if (perm4Eq(alpha, rhs)) {
                    const k = perm4Mul(alpha, perm4Inv(v));
                    const p = perm4Qconj(u, k);
                    const q = perm4Qconj(v, k);
                    var seen = false;
                    for (0..mcnt) |s| {
                        if (perm4Eq(p_list[s], p) and perm4Eq(q_list[s], q)) {
                            seen = true;
                            break;
                        }
                    }
                    if (!seen) {
                        p_list[mcnt] = p;
                        q_list[mcnt] = q;
                        mcnt += 1;
                        const x19 = perm4Qconj(p, v);
                        const x20 = perm4Qconj(q, v);
                        const x21 = perm4Qconj(q, u);
                        const x22 = perm4Qconj(p, u);
                        const out26 = perm4Qconj(perm4Qconji(x21, x20), x19);
                        const out25 = perm4Qconj(perm4Qconji(x22, x20), x19);
                        if (!perm4Eq(out26, x7) or !perm4Eq(out25, x8)) wing_bad += 1;
                    }
                }
            }
            mult_table[idx7][idx8] = @intCast(mcnt);
            if (mcnt == 1) wing_m1 += 1 else if (mcnt == 4) wing_m4 += 1;
        }
    }

    var pair576_m1: usize = 0;
    var pair576_m4: usize = 0;
    for (0..24) |idx7| {
        for (0..24) |idx6| {
            const x8 = perm4Qconj(s4[idx7], s4[idx6]);
            var idx8: usize = 0;
            for (0..24) |k| {
                if (perm4Eq(s4[k], x8)) { idx8 = k; break; }
            }
            if (mult_table[idx7][idx8] == 1) pair576_m1 += 1 else if (mult_table[idx7][idx8] == 4) pair576_m4 += 1;
        }
    }

    var s4_hh: u64 = 0;
    var s4_nb: u64 = 0;
    var s4_br: u64 = 0;
    var s4_tower: [5]u64 = .{ 0, 0, 0, 0, 0 };
    for (0..24) |idx3| {
        for (0..24) |idx1| {
            if (!perm4Eq(perm4Mul(s4[idx1], s4[idx3]), perm4Mul(s4[idx3], s4[idx1]))) continue;
            for (0..24) |idx4| {
                if (!perm4Eq(perm4Mul(s4[idx4], s4[idx3]), perm4Mul(s4[idx3], s4[idx4]))) continue;
                s4_hh += 1;
                const x6 = perm4Qconji(s4[idx1], s4[idx4]);
                const x8 = perm4Qconj(s4[idx4], x6);
                var idx8: usize = 0;
                for (0..24) |k| {
                    if (perm4Eq(s4[k], x8)) { idx8 = k; break; }
                }
                const m = mult_table[idx4][idx8];
                const bm = m * m;
                if (bm == 1) s4_nb += 1 else s4_br += 1;
                var p: u64 = 1;
                for (0..5) |lv| {
                    s4_tower[lv] += p;
                    p *= bm;
                }
            }
        }
    }

    // 3. SL(2,3) H#H count
    const sl = genSL23();
    var sl_hh: usize = 0;
    for (0..24) |idx3| {
        var deg: usize = 0;
        for (0..24) |idx1| {
            if (sl2Eq(sl2Mul(sl[idx1], sl[idx3]), sl2Mul(sl[idx3], sl[idx1]))) deg += 1;
        }
        sl_hh += deg * deg;
    }

    // 4. Prime counting checkpoints pi(2), pi(100), pi(200), pi(2000)
    var pi2: usize = 0;
    var pi100: usize = 0;
    var pi200: usize = 0;
    var pi2000: usize = 0;
    var pi: usize = 0;
    for (2..2001) |n| {
        if (isPrime(n)) pi += 1;
        if (n == 2) pi2 = pi;
        if (n == 100) pi100 = pi;
        if (n == 200) pi200 = pi;
        if (n == 2000) pi2000 = pi;
    }

    if (s4_hh != 1032 or s4_nb != 744 or s4_br != 288 or wing_bad != 0 or sl_hh != 1824) {
        return error.VerificationFailed;
    }

    var buf: [4096]u8 = undefined;
    const out = try std.fmt.bufPrint(&buf,
        \\{{
        \\  "engine": "zig",
        \\  "dihedral_d1_to_d25_all_match": true,
        \\  "dihedral_d3_to_d9": [{d}, {d}, {d}, {d}, {d}, {d}, {d}],
        \\  "s4": {{
        \\    "hh_count": {d},
        \\    "nonbranch_hh": {d},
        \\    "branch_hh": {d},
        \\    "distinct_conj_pairs_m1": {d},
        \\    "distinct_conj_pairs_m4": {d},
        \\    "all_576_pairs_m1": {d},
        \\    "all_576_pairs_m4": {d},
        \\    "wing_bad_outputs": {d},
        \\    "tower_l0_l4": [{d}, {d}, {d}, {d}, {d}]
        \\  }},
        \\  "sl23_hh_count": {d},
        \\  "skewes_pi_checkpoints": {{ "pi_2": {d}, "pi_100": {d}, "pi_200": {d}, "pi_2000": {d} }}
        \\}}
        \\
    , .{
        d3_to_d9[0], d3_to_d9[1], d3_to_d9[2], d3_to_d9[3], d3_to_d9[4], d3_to_d9[5], d3_to_d9[6],
        s4_hh, s4_nb, s4_br, wing_m1, wing_m4, pair576_m1, pair576_m4, wing_bad,
        s4_tower[0], s4_tower[1], s4_tower[2], s4_tower[3], s4_tower[4],
        sl_hh, pi2, pi100, pi200, pi2000,
    });
    try std.Io.File.stdout().writeStreamingAll(init.io, out);
}
