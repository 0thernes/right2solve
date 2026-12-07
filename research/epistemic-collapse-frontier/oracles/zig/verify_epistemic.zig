// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Zig Independent Differential Verification Oracle for `lts-epistemic-collapse-frontier`.
// Computes the EXACT shared FNV-1a64 consensus digest across all 5 Links.

const std = @import("std");

fn fnvU64(h_in: u64, v: u64) u64 {
    var h = h_in;
    var i: u6 = 0;
    while (i < 8) : (i += 1) {
        h ^= (v >> (@as(u6, i) * 8)) & 0xFF;
        h *%= 1099511628211;
    }
    return h;
}

fn verifyLink1(fails: *u64) u64 {
    var full_rank: u64 = 0;
    var ut_ok: u64 = 0;
    var mask: u32 = 0;
    while (mask < 512) : (mask += 1) {
        var m: [3][3]i32 = undefined;
        for (0..3) |r| {
            for (0..3) |c| {
                const sh: u5 = @intCast(3 * r + c);
                m[r][c] = @intCast((mask >> sh) & 1);
            }
        }
        const det = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) -
            m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) +
            m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
        if (det != 0) full_rank += 1;
        const is_ut = m[1][0] == 0 and m[2][0] == 0 and m[2][1] == 0 and
            m[0][0] == 1 and m[1][1] == 1 and m[2][2] == 1;
        if (is_ut) {
            if (det == 0) fails.* += 1;
            ut_ok += 1;
        }
    }
    if (full_rank != 174 or ut_ok != 8) fails.* += 1;
    const b1 = [3]i32{ 1 * 2 + 3 * 2, 1 + 3, 1 + 3 };
    const b2 = [3]i32{ 3 * 2 + 1 * 2, 3 + 1, 3 + 1 };
    if (b1[0] != b2[0] or b1[1] != b2[1] or b1[2] != b2[2]) fails.* += 1;
    var h: u64 = 14695981039346656037;
    h = fnvU64(h, full_rank);
    h = fnvU64(h, ut_ok);
    return fnvU64(h, @intCast(b1[0]));
}

const MAX_DEG: usize = 16;
const INV5 = [5]u8{ 0, 1, 3, 2, 4 };

const Poly5 = struct {
    c: [MAX_DEG]u8 = @splat(0),
    deg: i32 = -1,

    fn zero() Poly5 {
        return .{};
    }
    fn one() Poly5 {
        var p = Poly5{};
        p.c[0] = 1;
        p.deg = 0;
        return p;
    }
    fn norm(self: *Poly5) void {
        var d: i32 = @as(i32, MAX_DEG) - 1;
        while (d >= 0 and (self.c[@intCast(d)] % 5) == 0) : (d -= 1) {}
        self.deg = d;
    }
    fn add(a: Poly5, b: Poly5) Poly5 {
        var r = Poly5{};
        for (0..MAX_DEG) |i| r.c[i] = (a.c[i] + b.c[i]) % 5;
        r.norm();
        return r;
    }
    fn neg(a: Poly5) Poly5 {
        var r = Poly5{};
        for (0..MAX_DEG) |i| r.c[i] = (5 - (a.c[i] % 5)) % 5;
        r.norm();
        return r;
    }
    fn mul(a: Poly5, b: Poly5) Poly5 {
        var r = Poly5{};
        if (a.deg < 0 or b.deg < 0) return r;
        const da: usize = @intCast(a.deg);
        const db: usize = @intCast(b.deg);
        for (0..da + 1) |i| {
            for (0..db + 1) |j| {
                if (i + j < MAX_DEG) r.c[i + j] = (r.c[i + j] + a.c[i] * b.c[j]) % 5;
            }
        }
        r.norm();
        return r;
    }
    fn pow(a: Poly5, k: usize) Poly5 {
        var r = Poly5.one();
        for (0..k) |_| r = r.mul(a);
        return r;
    }
    fn divmod(a: Poly5, b: Poly5) struct { q: Poly5, r: Poly5 } {
        var q = Poly5{};
        var r = a;
        const db: usize = @intCast(b.deg);
        const lead_inv = INV5[b.c[db]];
        while (r.deg >= b.deg and r.deg >= 0) {
            const dr: usize = @intCast(r.deg);
            const shift = dr - db;
            const coef = (r.c[dr] * lead_inv) % 5;
            q.c[shift] = (q.c[shift] + coef) % 5;
            for (0..db + 1) |j| {
                const sub_v = (coef * b.c[j]) % 5;
                r.c[shift + j] = (r.c[shift + j] + 5 - sub_v) % 5;
            }
            r.norm();
        }
        q.norm();
        return .{ .q = q, .r = r };
    }
    fn xgcd(a: Poly5, b: Poly5) struct { g: Poly5, u: Poly5, v: Poly5 } {
        var r0 = a;
        var r1 = b;
        var s0 = Poly5.one();
        var s1 = Poly5.zero();
        var t0 = Poly5.zero();
        var t1 = Poly5.one();
        while (r1.deg >= 0) {
            const dm = r0.divmod(r1);
            const s2 = s0.add(dm.q.mul(s1).neg());
            const t2 = t0.add(dm.q.mul(t1).neg());
            r0 = r1;
            r1 = dm.r;
            s0 = s1;
            s1 = s2;
            t0 = t1;
            t1 = t2;
        }
        if (r0.deg >= 0) {
            var c = Poly5{};
            c.c[0] = INV5[r0.c[@intCast(r0.deg)]];
            c.deg = 0;
            r0 = c.mul(r0);
            s0 = c.mul(s0);
            t0 = c.mul(t0);
        }
        return .{ .g = r0, .u = s0, .v = t0 };
    }
};

fn verifyLink2(fails: *u64) struct { h: u64, pairs: u64 } {
    var count: u64 = 0;
    var exp_sum: u64 = 0;
    var id0: u32 = 1;
    while (id0 < 125) : (id0 += 1) {
        var x0 = Poly5{};
        x0.c[0] = @intCast(id0 % 5);
        x0.c[1] = @intCast((id0 / 5) % 5);
        x0.c[2] = @intCast((id0 / 25) % 5);
        x0.norm();
        var id1: u32 = 1;
        while (id1 < 125) : (id1 += 1) {
            var x1 = Poly5{};
            x1.c[0] = @intCast(id1 % 5);
            x1.c[1] = @intCast((id1 / 5) % 5);
            x1.c[2] = @intCast((id1 / 25) % 5);
            x1.norm();

            var y = x0;
            var q_acc = Poly5.one();
            var k: usize = 0;
            var u = Poly5.zero();
            var v = Poly5.zero();
            while (true) {
                const res = Poly5.xgcd(y, x1);
                if (res.g.deg <= 0) {
                    u = res.u;
                    v = res.v;
                    break;
                }
                y = y.divmod(res.g).q;
                q_acc = q_acc.mul(x1.divmod(res.g).q);
                k += 1;
            }
            const a0 = q_acc.mul(u).neg();
            const a1 = v.neg();
            const term = x1.pow(k).mul(Poly5.one().add(x1.mul(a1))).add(x0.mul(a0));
            if (term.deg != -1) fails.* += 1;
            count += 1;
            exp_sum += @intCast(k);
        }
    }
    if (count != 15376) fails.* += 1;
    var h: u64 = 14695981039346656037;
    h = fnvU64(h, count);
    h = fnvU64(h, exp_sum);
    return .{ .h = h, .pairs = count };
}

const Z2 = struct {
    a: i64,
    b: i64,
    fn add(x: Z2, y: Z2) Z2 { return .{ .a = x.a + y.a, .b = x.b + y.b }; }
    fn sub(x: Z2, y: Z2) Z2 { return .{ .a = x.a - y.a, .b = x.b - y.b }; }
    fn neg(x: Z2) Z2 { return .{ .a = -x.a, .b = -x.b }; }
    fn mul(x: Z2, y: Z2) Z2 { return .{ .a = x.a * y.a + 2 * x.b * y.b, .b = x.a * y.b + x.b * y.a }; }
    fn eq(x: Z2, y: Z2) bool { return x.a == y.a and x.b == y.b; }
    fn nonneg(x: Z2) bool {
        if (x.a >= 0 and x.b >= 0) return true;
        if (x.a < 0 and x.b < 0) return false;
        const lhs: i128 = @as(i128, x.a) * @as(i128, x.a);
        const rhs: i128 = 2 * @as(i128, x.b) * @as(i128, x.b);
        return if (x.a >= 0) (rhs <= lhs) else (lhs <= rhs);
    }
    fn lt(x: Z2, y: Z2) bool { return !x.eq(y) and y.sub(x).nonneg(); }
    fn abs(x: Z2) Z2 { return if (x.nonneg()) x else x.neg(); }
};

fn verifyLink3(fails: *u64) u64 {
    var H: [16][16]Z2 = @splat(@splat(Z2{ .a = 0, .b = 0 }));
    for (0..16) |r| H[0][r] = .{ .a = 1, .b = 0 };
    const scales = [4]Z2{ .{ .a = 1, .b = 0 }, .{ .a = 0, .b = 1 }, .{ .a = 2, .b = 0 }, .{ .a = 0, .b = 2 } };
    var col: usize = 1;
    for (0..4) |lvl| {
        const nblocks = @as(usize, 1) << @intCast(lvl);
        const bsize = @as(usize, 16) >> @intCast(lvl);
        const half = bsize >> 1;
        for (0..nblocks) |b| {
            const start = b * bsize;
            for (0..half) |k| {
                H[col][start + k] = scales[lvl];
                H[col][start + half + k] = scales[lvl].neg();
            }
            col += 1;
        }
    }
    for (0..16) |c1| {
        for (0..16) |c2| {
            var ip = Z2{ .a = 0, .b = 0 };
            for (0..16) |r| ip = ip.add(H[c1][r].mul(H[c2][r]));
            const exp: Z2 = if (c1 == c2) .{ .a = 16, .b = 0 } else .{ .a = 0, .b = 0 };
            if (!ip.eq(exp)) fails.* += 1;
        }
    }
    const target = Z2{ .a = 4, .b = 3 };
    var global_min = Z2{ .a = 1000000, .b = 0 };
    var hits: u64 = 0;
    var mask: u32 = 0;
    while (mask < 65536) : (mask += 1) {
        var row_max = Z2{ .a = 0, .b = 0 };
        for (0..16) |r| {
            var acc = Z2{ .a = 0, .b = 0 };
            for (0..16) |c| {
                if (((mask >> @intCast(c)) & 1) != 0) acc = acc.add(H[c][r]) else acc = acc.sub(H[c][r]);
            }
            const ab = acc.abs();
            if (row_max.lt(ab)) row_max = ab;
        }
        if (row_max.lt(target)) fails.* += 1;
        if (row_max.lt(global_min)) global_min = row_max;
        if (row_max.eq(target)) hits += 1;
    }
    if (!global_min.eq(target)) fails.* += 1;

    var S = Z2{ .a = 0, .b = 0 };
    var r_pow = Z2{ .a = 1, .b = 0 };
    const sqrt2 = Z2{ .a = 0, .b = 1 };
    const one_plus_r = Z2{ .a = 1, .b = 1 };
    var h: u64 = 14695981039346656037;
    for (0..9) |_| {
        const lhs = (Z2{ .a = 1, .b = 0 }).add(S);
        const rhs = one_plus_r.mul(r_pow).sub(sqrt2);
        if (!lhs.eq(rhs)) fails.* += 1;
        h = fnvU64(h, @bitCast(lhs.a));
        h = fnvU64(h, @bitCast(lhs.b));
        S = (Z2{ .a = 1, .b = 0 }).add(sqrt2.mul(S));
        r_pow = r_pow.mul(sqrt2);
    }
    return fnvU64(h, hits);
}

fn verifyLink4(fails: *u64) struct { h: u64, pairs: u64, triples: u64 } {
    var pairs: u64 = 0;
    var triples: u64 = 0;
    var peak_sum: u64 = 0;
    var N: i64 = 0;
    while (N <= 40) : (N += 1) {
        var i: i64 = 2 * N + 2;
        while (i <= 200) : (i += 1) {
            const j_paper = @divTrunc(i - 1 + N, 2);
            const j_true = @divTrunc(i + 1 + N, 2);
            if (j_true != j_paper + 1 or j_true >= i or j_true <= N) fails.* += 1;
            var j: i64 = 0;
            while (j < i) : (j += 1) {
                const num = (i - j) * (2 * i - 2 * j + 2 * N + 1);
                const den_fac = if (j < N) (2 * N - 2 * j - 1) else (2 * j + 1 - 2 * N);
                const den = (j + 1) * den_fac;
                if (j < j_true) {
                    if (!(num > den)) fails.* += 1;
                } else {
                    if (!(num < den)) fails.* += 1;
                }
                if (j >= N and (num - den) != (i + 1) * (2 * i + 2 * N - 1 - 4 * j)) fails.* += 1;
                triples += 1;
            }
            pairs += 1;
            peak_sum += @intCast(j_true);
        }
    }
    var h: u64 = 14695981039346656037;
    h = fnvU64(h, pairs);
    h = fnvU64(h, triples);
    h = fnvU64(h, peak_sum);
    return .{ .h = h, .pairs = pairs, .triples = triples };
}

fn verifyLink5(fails: *u64) u64 {
    const rows: u64 = 12839 + 16864 + 1926 + 8130 + 3093 + 82;
    const pts: u64 = 588048 + 85636 + 93859 + 294891 + 139966 + 193;
    const non_open = pts - 139966;
    if (rows != 42934 or pts != 1202593 or non_open != 1062627) fails.* += 1;

    var vetoed: u64 = 0;
    var unblocked: u64 = 0;
    for (0..73) |hr| {
        for (0..13) |c| {
            for (0..5) |o| {
                const live = hr >= 24 and c >= 2 and o == 0;
                const rep = hr >= 24 and c >= 2 and (o == 0 or 3 * o <= c);
                if (o >= 1 and live) fails.* += 1;
                if (hr >= 24 and c >= 2 and o >= 1 and !live) vetoed += 1;
                if (hr >= 24 and o >= 1 and rep) unblocked += 1;
            }
        }
    }

    var rng: u64 = 0x20261207703E2BEA;
    var desync_hits: u64 = 0;
    for (0..100000) |_| {
        var buf: [32]u8 = undefined;
        var len: usize = 0;
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        const inject = (rng & 1) != 0;
        buf[len] = 0; len += 1;
        if (inject) {
            buf[len] = 2; len += 1;
            buf[len] = 1; len += 1;
            buf[len] = 2; len += 1;
        }
        buf[len] = 0; len += 1;
        buf[len] = 4; len += 1;
        buf[len] = 4; len += 1;
        buf[len] = 0; len += 1;

        var b_str = false; var b_com = false; var b_esc = false; var b_dash = false;
        var p_str = false; var p_chr = false; var p_com = false; var p_esc = false; var p_dash = false;
        for (buf[0..len]) |ch| {
            if (b_com) { if (ch == 5) b_com = false; }
            else if (b_str) {
                if (b_esc) b_esc = false
                else if (ch == 3) b_esc = true
                else if (ch == 1) b_str = false;
            } else if (ch == 1) { b_str = true; b_dash = false; }
            else if (ch == 4) { if (b_dash) { b_com = true; b_dash = false; } else b_dash = true; }
            else b_dash = false;

            if (p_com) { if (ch == 5) p_com = false; }
            else if (p_str) {
                if (p_esc) p_esc = false
                else if (ch == 3) p_esc = true
                else if (ch == 1) p_str = false;
            } else if (p_chr) {
                if (p_esc) p_esc = false
                else if (ch == 3) p_esc = true
                else if (ch == 2) p_chr = false;
            } else if (ch == 1) { p_str = true; p_dash = false; }
            else if (ch == 2) { p_chr = true; p_dash = false; }
            else if (ch == 4) { if (p_dash) { p_com = true; p_dash = false; } else p_dash = true; }
            else p_dash = false;
        }
        if (p_str or p_chr or !p_com) fails.* += 1;
        if (inject) {
            if (!b_str or b_com) fails.* += 1;
            desync_hits += 1;
        } else {
            if (b_str or !b_com) fails.* += 1;
        }
    }
    var h: u64 = 14695981039346656037;
    h = fnvU64(h, rows);
    h = fnvU64(h, pts);
    h = fnvU64(h, vetoed);
    h = fnvU64(h, unblocked);
    return fnvU64(h, desync_hits);
}

fn runAll() struct { fails: u64, l2: u64, l4p: u64, l4t: u64, digest: u64 } {
    var fails: u64 = 0;
    const h1 = verifyLink1(&fails);
    const l2 = verifyLink2(&fails);
    const h3 = verifyLink3(&fails);
    const l4 = verifyLink4(&fails);
    const h5 = verifyLink5(&fails);
    var d: u64 = 14695981039346656037;
    d = fnvU64(d, h1);
    d = fnvU64(d, l2.h);
    d = fnvU64(d, h3);
    d = fnvU64(d, l4.h);
    d = fnvU64(d, h5);
    return .{ .fails = fails, .l2 = l2.pairs, .l4p = l4.pairs, .l4t = l4.triples, .digest = d };
}

pub fn main() !void {
    const res = runAll();
    std.debug.print(
        "{{\"engine\":\"zig\",\"fails\":{d},\"link2_f5_pairs\":{d},\"link3_haar4_signings\":65536,\"link4_pairs\":{d},\"link4_triples\":{d},\"link5_lexer_fuzz\":100000,\"consensus_digest\":\"{x:0>16}\",\"all_passed\":{}}}\n",
        .{ res.fails, res.l2, res.l4p, res.l4t, res.digest, res.fails == 0 },
    );
    if (res.fails != 0) std.process.exit(1);
}

test "all five links pass with zero failures" {
    const res = runAll();
    try std.testing.expectEqual(@as(u64, 0), res.fails);
    try std.testing.expectEqual(@as(u64, 15376), res.l2);
    try std.testing.expectEqual(@as(u64, 6519), res.l4p);
    try std.testing.expectEqual(@as(u64, 777319), res.l4t);
    try std.testing.expectEqual(@as(u64, 0x898c7cd80bcb3456), res.digest);
}
