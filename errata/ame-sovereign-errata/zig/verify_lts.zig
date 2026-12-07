// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Independent Zig 0.17 differential verification oracle (`zig test` + `zig run -O ReleaseFast`).

const std = @import("std");

const Rat = struct {
    num: i128,
    den: i128,

    fn gcdAbs(a_in: i128, b_in: i128) i128 {
        var a: u128 = if (a_in < 0) @intCast(-a_in) else @intCast(a_in);
        var b: u128 = if (b_in < 0) @intCast(-b_in) else @intCast(b_in);
        while (b != 0) {
            const r = a % b;
            a = b;
            b = r;
        }
        return if (a == 0) 1 else @intCast(a);
    }

    fn init(n_in: i128, d_in: i128) Rat {
        const n = if (d_in < 0) -n_in else n_in;
        const d = if (d_in < 0) -d_in else d_in;
        const g = gcdAbs(n, d);
        return .{ .num = @divExact(n, g), .den = @divExact(d, g) };
    }

    fn add(a: Rat, b: Rat) Rat {
        return init(a.num * b.den + b.num * a.den, a.den * b.den);
    }
    fn sub(a: Rat, b: Rat) Rat {
        return init(a.num * b.den - b.num * a.den, a.den * b.den);
    }
    fn mul(a: Rat, b: Rat) Rat {
        return init(a.num * b.num, a.den * b.den);
    }
    fn div(a: Rat, b: Rat) Rat {
        return init(a.num * b.den, a.den * b.num);
    }
    fn eql(a: Rat, b: Rat) bool {
        return a.num == b.num and a.den == b.den;
    }
};

fn verifyC4Eigenvector() bool {
    const vr = [8]i64{ 0, 1, 0, -1, 1, 0, -1, 0 };
    const vi = [8]i64{ -1, 0, 1, 0, 0, 1, 0, -1 };
    var mr = [8]i64{ 0, 0, 0, 0, 0, 0, 0, 0 };
    var mi = [8]i64{ 0, 0, 0, 0, 0, 0, 0, 0 };
    for (0..4) |i| {
        const prev = (i + 3) % 4;
        mr[i] = (vr[i] - vr[prev]) - vr[prev + 4];
        mi[i] = (vi[i] - vi[prev]) - vi[prev + 4];
        mr[i + 4] = (vr[prev] - vr[i]) + vr[i + 4];
        mi[i + 4] = (vi[prev] - vi[i]) + vi[i + 4];
    }
    for (0..8) |i| {
        if (mr[i] != -vi[i] or mi[i] != vr[i]) return false;
    }
    return true;
}

fn cycleMinRe(n: usize) f64 {
    var best: f64 = 1e30;
    const nf: f64 = @floatFromInt(n);
    for (1..n) |k| {
        const kf: f64 = @floatFromInt(k);
        const th = 2.0 * std.math.pi * kf / nf;
        const c = @cos(th);
        const s = @sin(th);
        const dr = 4.0 * c - 3.0 * (c * c - s * s);
        const di = 4.0 * s - 3.0 * (2.0 * c * s);
        const r = @sqrt(dr * dr + di * di);
        const sr = @sqrt(@max(0.0, 0.5 * (r + dr)));
        const re2 = 0.5 * ((2.0 - c) - sr);
        if (re2 < best) best = re2;
    }
    return best;
}

fn countSym2Mod(p: u64, target_rank: u32, tr_in: u64) u64 {
    const tr = tr_in % p;
    var cnt: u64 = 0;
    var a: u64 = 0;
    while (a < p) : (a += 1) {
        const d = (tr + p - a) % p;
        var b: u64 = 0;
        while (b < p) : (b += 1) {
            var rk: u32 = 0;
            if (a != 0 or b != 0 or d != 0) {
                const det = ((a * d) % p + p - (b * b) % p) % p;
                rk = if (det == 0) 1 else 2;
            }
            if (rk == target_rank) cnt += 1;
        }
    }
    return cnt;
}

fn gcdU64(a_in: u64, b_in: u64) u64 {
    var a = a_in;
    var b = b_in;
    while (b != 0) {
        const r = a % b;
        a = b;
        b = r;
    }
    return a;
}

fn lpf(n_in: u64) u64 {
    var n = n_in;
    var g: u64 = 1;
    while (n % 2 == 0) {
        g = 2;
        n /= 2;
    }
    var d: u64 = 3;
    while (d * d <= n) : (d += 2) {
        while (n % d == 0) {
            g = d;
            n /= d;
        }
    }
    if (n > 1) g = n;
    return g;
}

fn a357127(n: u64) u64 {
    const p = @max(lpf(n - 1), lpf(n * n + n + 1));
    return if (p > n) p else 1;
}

fn verifyMo217457() bool {
    const m0 = Rat.init(1, 4);
    const m1 = Rat.init(3, 4);
    const z = Rat.init(0, 1);
    var alpha: [12]Rat = undefined;
    var beta: [12]Rat = undefined;
    alpha[0] = Rat.init(1, 1);
    alpha[1] = z;
    alpha[2] = Rat.init(-16, 1);
    beta[0] = z;
    beta[1] = Rat.init(1, 1);
    beta[2] = Rat.init(-7, 1);

    for (0..9) |n| {
        const idx = n + 3;
        const ma = if (idx - 2 == 0) m0 else if (idx - 2 == 1) m1 else z;
        const fa = z.sub(ma);
        var conv = z;
        for (0..idx) |k| {
            const ak = if (k == 0) m0 else if (k == 1) m1 else z;
            const j = idx - 1 - k;
            const bj = if (j == 0) m0 else if (j == 1) m1 else z;
            conv = conv.add(ak.mul(bj));
        }
        const fb = fa.mul(m0).add(m0.mul(conv));
        var sa = z;
        var sb = z;
        for (0..(n + 2)) |k| {
            const sk = if (k + 1 == 3) m1 else z;
            sa = sa.add(sk.mul(alpha[n + 2 - k]));
            sb = sb.add(sk.mul(beta[n + 2 - k]));
        }
        alpha[idx] = alpha[n].add(fa).sub(sa).div(m0);
        beta[idx] = beta[n].add(fb).sub(sb).div(m0);
    }

    const exp_d1 = [6]i128{ 1, 16, 10, 1, 16, 10 };
    const exp_d2 = [4]i128{ -7, -1, -16, -10 };
    for (0..6) |n| {
        const d1 = alpha[n].mul(beta[n + 1]).sub(beta[n].mul(alpha[n + 1]));
        if (!d1.eql(Rat.init(exp_d1[n], 1))) return false;
    }
    for (0..4) |n| {
        const d2 = alpha[n].mul(beta[n + 2]).sub(beta[n].mul(alpha[n + 2]));
        if (!d2.eql(Rat.init(exp_d2[n], 1))) return false;
    }
    return true;
}

const W5Result = struct { cuts: usize, paulis: usize, ok: bool };

fn verifyW5Ame6() W5Result {
    const edges = [10][2]u6{
        .{ 0, 1 }, .{ 1, 2 }, .{ 2, 3 }, .{ 3, 4 }, .{ 4, 0 },
        .{ 0, 5 }, .{ 1, 5 }, .{ 2, 5 }, .{ 3, 5 }, .{ 4, 5 },
    };
    var amp: [64]i64 = undefined;
    for (0..64) |x| {
        var par: u64 = 0;
        for (edges) |e| {
            par ^= ((x >> e[0]) & 1) & ((x >> e[1]) & 1);
        }
        amp[x] = if (par == 0) 1 else -1;
    }

    var cuts_ok: usize = 0;
    for (0..6) |a| {
        for ((a + 1)..6) |b| {
            for ((b + 1)..6) |c| {
                const s = [3]u6{ @intCast(a), @intCast(b), @intCast(c) };
                var sc: [3]u6 = undefined;
                var idx: usize = 0;
                for (0..6) |q| {
                    if (q != a and q != b and q != c) {
                        sc[idx] = @intCast(q);
                        idx += 1;
                    }
                }
                var perfect = true;
                var scaled_purity: i64 = 0;
                for (0..8) |u| {
                    for (0..8) |w| {
                        var g: i64 = 0;
                        for (0..8) |v| {
                            var xu: usize = 0;
                            var xw: usize = 0;
                            for (0..3) |bit| {
                                const bshift: u6 = @intCast(bit);
                                if (((u >> bshift) & 1) == 1) xu |= (@as(usize, 1) << s[bit]);
                                if (((w >> bshift) & 1) == 1) xw |= (@as(usize, 1) << s[bit]);
                                if (((v >> bshift) & 1) == 1) {
                                    xu |= (@as(usize, 1) << sc[bit]);
                                    xw |= (@as(usize, 1) << sc[bit]);
                                }
                            }
                            g += amp[xu] * amp[xw];
                        }
                        scaled_purity += g * g;
                        if (g != (if (u == w) @as(i64, 8) else @as(i64, 0))) perfect = false;
                    }
                }
                if (perfect and scaled_purity == 512) cuts_ok += 1;
            }
        }
    }

    var paulis_ok: usize = 0;
    for (0..64) |xm| {
        for (0..64) |zm| {
            const wt = @popCount(@as(u8, @intCast(xm | zm)));
            if (wt >= 1 and wt <= 3) {
                var sum: i64 = 0;
                for (0..64) |x| {
                    const zp = @popCount(@as(u8, @intCast(x & zm))) & 1;
                    sum += amp[x] * amp[x ^ xm] * (if (zp == 0) @as(i64, 1) else @as(i64, -1));
                }
                if (sum == 0) paulis_ok += 1;
            }
        }
    }
    return .{ .cuts = cuts_ok, .paulis = paulis_ok, .ok = cuts_ok == 20 and paulis_ok == 693 };
}

pub fn main() !void {
    const c4_ok = verifyC4Eigenvector();
    var phase_ok = cycleMinRe(2) > 0.0 and cycleMinRe(3) > 0.0 and @abs(cycleMinRe(4)) < 1e-12;
    for (5..21) |n| {
        if (cycleMinRe(n) >= 0.0) phase_ok = false;
    }
    var mo298_ok = countSym2Mod(2, 1, 0) == 1 and countSym2Mod(2, 1, 1) == 2 and
        countSym2Mod(5, 2, 0) == 16 and countSym2Mod(5, 2, 1) == 21;
    for ([_]u64{ 3, 7, 11, 19, 23, 31 }) |p| {
        if (countSym2Mod(p, 1, 0) != 0 or countSym2Mod(p, 1, 1) != p + 1) mo298_ok = false;
    }

    var conj1_fail: u64 = 0;
    var conj2_ce: u64 = 0;
    var n: u64 = 2;
    while (n <= 5000) : (n += 1) {
        const p = a357127(n);
        if (p > 1) {
            const m = p - n - 1;
            if (m < 2 or a357127(m) != p) conj1_fail += 1;
            if (n < m) {
                const qn = n * n + n + 1;
                const qm = m * m + m + 1;
                const g = gcdU64(qn, qm);
                if (g != p * gcdU64(qn / p, m - n)) conj1_fail += 1;
                if (g != p) conj2_ce += 1;
            }
        }
    }
    const a357_ok = conj1_fail == 0 and conj2_ce == 206;
    const mo217_ok = verifyMo217457();
    const w5 = verifyW5Ame6();
    const all_ok = c4_ok and phase_ok and mo298_ok and a357_ok and mo217_ok and w5.ok;

    std.debug.print(
        "{{\"engine\":\"zig-releasefast\",\"c4_ok\":{},\"phase_ok\":{},\"mo298064_ok\":{},\"a357127_conj2_ce\":{},\"mo217457_ok\":{},\"w5_cuts\":{},\"w5_paulis\":{},\"all_passed\":{}}}\n",
        .{ c4_ok, phase_ok, mo298_ok, conj2_ce, mo217_ok, w5.cuts, w5.paulis, all_ok },
    );
    if (!all_ok) return error.VerificationFailed;
}

test "all sovereign zig differential checks pass" {
    try std.testing.expect(verifyC4Eigenvector());
    try std.testing.expect(cycleMinRe(2) > 0.0);
    try std.testing.expect(cycleMinRe(3) > 0.0);
    try std.testing.expect(@abs(cycleMinRe(4)) < 1e-12);
    try std.testing.expect(cycleMinRe(5) < 0.0);
    try std.testing.expectEqual(@as(u64, 0), countSym2Mod(3, 1, 0));
    try std.testing.expectEqual(@as(u64, 4), countSym2Mod(3, 1, 1));
    try std.testing.expect(verifyMo217457());
    const w5 = verifyW5Ame6();
    try std.testing.expectEqual(@as(usize, 20), w5.cuts);
    try std.testing.expectEqual(@as(usize, 693), w5.paulis);
    try std.testing.expect(w5.ok);
}
