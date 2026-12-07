// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Zig Native Differential Oracle

const std = @import("std");
extern "c" fn printf([*c]const u8, ...) c_int;

const FNV_OFFSET: u64 = 14695981039346656037;
const FNV_PRIME: u64 = 1099511628211;

fn fnvU64(h_in: u64, v: u64) u64 {
    var h = h_in;
    var s: u6 = 0;
    while (true) : (s += 8) {
        h ^= (v >> s) & 0xFF;
        h *%= FNV_PRIME;
        if (s == 56) break;
    }
    return h;
}

fn isPrime(n: u32) bool {
    if (n < 2) return false;
    var d: u32 = 2;
    while (d * d <= n) : (d += 1) {
        if (n % d == 0) return false;
    }
    return true;
}

fn isqrtU64(n_in: u64) u64 {
    var n = n_in;
    var x: u64 = 0;
    var bit: u64 = @as(u64, 1) << 30;
    while (bit > n) bit >>= 2;
    while (bit != 0) {
        if (n >= x + bit) {
            n -= x + bit;
            x = (x >> 1) + bit;
        } else {
            x >>= 1;
        }
        bit >>= 2;
    }
    return x;
}

fn buildW(ps: []const u32, w: []u8) u32 {
    var sum: u32 = 0;
    for (0..w.len) |u| {
        var c: u32 = 0;
        for (ps) |p| {
            if (@as(u32, @intCast(u)) % p == 0) c += 1;
        }
        const v: u8 = if (c >= 2) 2 else @intCast(c);
        w[u] = v;
        sum += v;
    }
    return sum;
}

fn slidingMax(w: []const u8, r: usize) u32 {
    if (r == 0) return 0;
    const m = w.len;
    var cur: u32 = 0;
    for (0..r) |i| cur += w[i % m];
    var best = cur;
    for (1..m) |u| {
        cur = cur - w[u - 1] + w[(u + r - 1) % m];
        if (cur > best) best = cur;
    }
    return best;
}

const STRASSEN_U = [7][4]i8{
    .{ 1, 0, 0, 1 }, .{ 0, 0, 1, 1 }, .{ 1, 0, 0, 0 }, .{ 0, 0, 0, 1 },
    .{ 1, 1, 0, 0 }, .{ -1, 0, 1, 0 }, .{ 0, 1, 0, -1 },
};
const STRASSEN_V = [7][4]i8{
    .{ 1, 0, 0, 1 }, .{ 1, 0, 0, 0 }, .{ 0, 1, 0, -1 }, .{ -1, 0, 1, 0 },
    .{ 0, 0, 0, 1 }, .{ 1, 1, 0, 0 }, .{ 0, 0, 1, 1 },
};
const STRASSEN_W = [4][7]i8{
    .{ 1, 0, 0, 1, -1, 0, 1 },
    .{ 0, 0, 1, 0, 1, 0, 0 },
    .{ 0, 1, 0, 1, 0, 0, 0 },
    .{ 1, -1, 1, 0, 0, 1, 0 },
};

const LADERMAN_U = [23][9]i8{
    .{ 1, 1, 1, -1, -1, 0, 0, -1, -1 }, .{ 1, 0, 0, -1, 0, 0, 0, 0, 0 }, .{ 0, 0, 0, 0, 1, 0, 0, 0, 0 },
    .{ -1, 0, 0, 1, 1, 0, 0, 0, 0 }, .{ 0, 0, 0, 1, 1, 0, 0, 0, 0 }, .{ 1, 0, 0, 0, 0, 0, 0, 0, 0 },
    .{ -1, 0, 0, 0, 0, 0, 1, 1, 0 }, .{ -1, 0, 0, 0, 0, 0, 1, 0, 0 }, .{ 0, 0, 0, 0, 0, 0, 1, 1, 0 },
    .{ 1, 1, 1, 0, -1, -1, -1, -1, 0 }, .{ 0, 0, 0, 0, 0, 0, 0, 1, 0 }, .{ 0, 0, -1, 0, 0, 0, 0, 1, 1 },
    .{ 0, 0, 1, 0, 0, 0, 0, 0, -1 }, .{ 0, 0, 1, 0, 0, 0, 0, 0, 0 }, .{ 0, 0, 0, 0, 0, 0, 0, 1, 1 },
    .{ 0, 0, -1, 0, 1, 1, 0, 0, 0 }, .{ 0, 0, 1, 0, 0, -1, 0, 0, 0 }, .{ 0, 0, 0, 0, 1, 1, 0, 0, 0 },
    .{ 0, 1, 0, 0, 0, 0, 0, 0, 0 }, .{ 0, 0, 0, 0, 0, 1, 0, 0, 0 }, .{ 0, 0, 0, 1, 0, 0, 0, 0, 0 },
    .{ 0, 0, 0, 0, 0, 0, 1, 0, 0 }, .{ 0, 0, 0, 0, 0, 0, 0, 0, 1 },
};
const LADERMAN_V = [23][9]i8{
    .{ 0, 0, 0, 0, 1, 0, 0, 0, 0 }, .{ 0, -1, 0, 0, 1, 0, 0, 0, 0 }, .{ -1, 1, 0, 1, -1, -1, -1, 0, 1 },
    .{ 1, -1, 0, 0, 1, 0, 0, 0, 0 }, .{ -1, 1, 0, 0, 0, 0, 0, 0, 0 }, .{ 1, 0, 0, 0, 0, 0, 0, 0, 0 },
    .{ 1, 0, -1, 0, 0, 1, 0, 0, 0 }, .{ 0, 0, 1, 0, 0, -1, 0, 0, 0 }, .{ -1, 0, 1, 0, 0, 0, 0, 0, 0 },
    .{ 0, 0, 0, 0, 0, 1, 0, 0, 0 }, .{ -1, 0, 1, 1, -1, -1, -1, 1, 0 }, .{ 0, 0, 0, 0, 1, 0, 1, -1, 0 },
    .{ 0, 0, 0, 0, 1, 0, 0, -1, 0 }, .{ 0, 0, 0, 0, 0, 0, 1, 0, 0 }, .{ 0, 0, 0, 0, 0, 0, -1, 1, 0 },
    .{ 0, 0, 0, 0, 0, 1, 1, 0, -1 }, .{ 0, 0, 0, 0, 0, 1, 0, 0, -1 }, .{ 0, 0, 0, 0, 0, 0, -1, 0, 1 },
    .{ 0, 0, 0, 1, 0, 0, 0, 0, 0 }, .{ 0, 0, 0, 0, 0, 0, 0, 1, 0 }, .{ 0, 0, 1, 0, 0, 0, 0, 0, 0 },
    .{ 0, 1, 0, 0, 0, 0, 0, 0, 0 }, .{ 0, 0, 0, 0, 0, 0, 0, 0, 1 },
};
const LADERMAN_W = [9][23]i8{
    .{ 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0 },
    .{ 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0 },
    .{ 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0 },
    .{ 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0 },
    .{ 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0 },
    .{ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0 },
    .{ 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0 },
    .{ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0 },
    .{ 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 },
};

pub fn main() !void {
    const allocator = std.heap.page_allocator;
    var h: u64 = FNV_OFFSET;

    var primes: [128]u32 = undefined;
    var nprimes: usize = 0;
    for (2..501) |p| {
        if (isPrime(@intCast(p))) {
            primes[nprimes] = @intCast(p);
            nprimes += 1;
        }
    }

    var w3: [30]u8 = undefined;
    var w4: [210]u8 = undefined;
    var w5: [2310]u8 = undefined;
    const w6 = try allocator.alloc(u8, 30030);
    defer allocator.free(w6);

    const e3 = buildW(&[_]u32{ 2, 3, 5 }, &w3);
    const e4 = buildW(&[_]u32{ 2, 3, 5, 7 }, &w4);
    const e5 = buildW(&[_]u32{ 2, 3, 5, 7, 11 }, &w5);
    const e6 = buildW(&[_]u32{ 2, 3, 5, 7, 11, 13 }, w6);

    const ww3 = (30 / 2 + 30 / 3 + 30 / 5) - e3;
    const ww4 = (210 / 2 + 210 / 3 + 210 / 5 + 210 / 7) - e4;
    const ww5 = (2310 / 2 + 2310 / 3 + 2310 / 5 + 2310 / 7 + 2310 / 11) - e5;
    const ww6 = (30030 / 2 + 30030 / 3 + 30030 / 5 + 30030 / 7 + 30030 / 11 + 30030 / 13) - e6;

    for ([_]u32{ e3, ww3, e4, ww4, e5, ww5, e6, ww6 }) |v| h = fnvU64(h, v);

    for (1..501) |n_usize| {
        const n: u32 = @intCast(n_usize);
        var bare: u32 = 0;
        var rem3: u32 = 0;
        var rem4: u32 = 0;
        var rem5: u32 = 0;
        var rem6: u32 = 0;
        for (primes[0..nprimes]) |p| {
            if (p > n) break;
            const c = (n + p - 1) / p;
            bare += c;
            if (p > 5) rem3 += c;
            if (p > 7) rem4 += c;
            if (p > 11) rem5 += c;
            if (p > 13) rem6 += c;
        }
        const ub3 = if (n >= 5) (n / 30) * e3 + slidingMax(&w3, n % 30) + rem3 else bare;
        const ub4 = if (n >= 7) (n / 210) * e4 + slidingMax(&w4, n % 210) + rem4 else bare;
        const ub5 = if (n >= 11) (n / 2310) * e5 + slidingMax(&w5, n % 2310) + rem5 else bare;
        h = fnvU64(h, n);
        h = fnvU64(h, bare);
        h = fnvU64(h, ub3);
        h = fnvU64(h, ub4);
        h = fnvU64(h, ub5);
        if (n <= 320) {
            const ub6 = if (n >= 13) slidingMax(w6, n) + rem6 else bare;
            h = fnvU64(h, ub6);
        }
    }

    const NMAX: usize = 100000;
    const is_s2 = try allocator.alloc(u8, NMAX + 1);
    defer allocator.free(is_s2);
    @memset(is_s2, 0);
    const lim: usize = @intCast(isqrtU64(NMAX));
    for (0..lim + 1) |x| {
        const x2 = x * x;
        for (x..lim + 1) |y| {
            const s = x2 + y * y;
            if (s > NMAX) break;
            is_s2[s] = 1;
        }
    }
    var s2_count: u64 = 0;
    for (is_s2) |v| s2_count += v;
    var rec_a: [64]u64 = undefined;
    var rec_b: [64]u64 = undefined;
    var rec_g: [64]u64 = undefined;
    var nrec: usize = 0;
    var prev: usize = 0;
    var max_gap: usize = 0;
    for (1..NMAX + 1) |n| {
        if (is_s2[n] != 0) {
            const g = n - prev;
            if (g > max_gap) {
                max_gap = g;
                rec_a[nrec] = prev;
                rec_b[nrec] = n;
                rec_g[nrec] = g;
                nrec += 1;
            }
            prev = n;
        }
    }
    var bc_ok: u64 = 1;
    for (0..NMAX + 1) |nu| {
        const n: u64 = nu;
        const x = isqrtU64(n);
        const y = isqrtU64(n - x * x) + 1;
        const m = x * x + y * y;
        const d = m - n - 1;
        const d2 = d * d;
        if (!(m > n and d2 * d2 <= 64 * n)) {
            bc_ok = 0;
            break;
        }
    }
    h = fnvU64(h, s2_count);
    h = fnvU64(h, nrec);
    h = fnvU64(h, bc_ok);
    for (0..nrec) |i| {
        h = fnvU64(h, rec_a[i]);
        h = fnvU64(h, rec_b[i]);
        h = fnvU64(h, rec_g[i]);
    }

    var smis: u64 = 0;
    var lmis: u64 = 0;
    for (0..4) |e| {
        const r = e / 2;
        const c = e % 2;
        for (0..4) |i| {
            const ia = i / 2;
            const ka = i % 2;
            for (0..4) |j| {
                const kb = j / 2;
                const jb = j % 2;
                const expv: i64 = if (ia == r and jb == c and ka == kb) 1 else 0;
                var got: i64 = 0;
                for (0..7) |m| {
                    got += @as(i64, STRASSEN_W[e][m]) * @as(i64, STRASSEN_U[m][i]) * @as(i64, STRASSEN_V[m][j]);
                }
                if (got != expv) smis += 1;
                h = fnvU64(h, @bitCast(got));
            }
        }
    }
    for (0..9) |e| {
        const r = e / 3;
        const c = e % 3;
        for (0..9) |i| {
            const ia = i / 3;
            const ka = i % 3;
            for (0..9) |j| {
                const kb = j / 3;
                const jb = j % 3;
                const expv: i64 = if (ia == r and jb == c and ka == kb) 1 else 0;
                var got: i64 = 0;
                for (0..23) |m| {
                    got += @as(i64, LADERMAN_W[e][m]) * @as(i64, LADERMAN_U[m][i]) * @as(i64, LADERMAN_V[m][j]);
                }
                if (got != expv) lmis += 1;
                h = fnvU64(h, @bitCast(got));
            }
        }
    }
    h = fnvU64(h, smis);
    h = fnvU64(h, lmis);

    _ = printf("{\"engine\":\"zig\",\"digest_fnv1a64\":\"%016llx\",\"s2_count\":%llu,\"records\":%llu,\"strassen_mismatches\":%llu,\"laderman_mismatches\":%llu}\n", h, s2_count, @as(u64, nrec), smis, lmis);
    if (smis != 0 or lmis != 0 or bc_ok != 1) return error.OracleMismatch;
}
