// Independent Zig verification oracle for `lts-chebyshev-erdos-errata`
// Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
// License: Apache-2.0

const std = @import("std");

fn hasAp(k: usize, n: usize, mask: u32) bool {
    if (k == 0) return false;
    var a: usize = 0;
    while (a < n) : (a += 1) {
        if (((mask >> @intCast(a)) & 1) == 0) continue;
        var d: usize = 1;
        while (a + (k - 1) * d < n) : (d += 1) {
            var ok = true;
            var j: usize = 1;
            while (j < k) : (j += 1) {
                if (((mask >> @intCast(a + j * d)) & 1) == 0) {
                    ok = false;
                    break;
                }
            }
            if (ok) return true;
        }
    }
    return false;
}

fn apStats(k: usize, n: usize) struct { best: u32, count: u64 } {
    const total: u32 = @as(u32, 1) << @intCast(n);
    var best: u32 = 0;
    var count: u64 = 0;
    var mask: u32 = 0;
    while (mask < total) : (mask += 1) {
        if (!hasAp(k, n, mask)) {
            count += 1;
            const pc: u32 = @popCount(mask);
            if (pc > best) best = pc;
        }
    }
    return .{ .best = best, .count = count };
}

fn chebCMod(p: u64, m: u64, x: u64) u64 {
    if (p == 0) return 0;
    var a: u64 = 2 % p;
    if (m == 0) return a;
    const xr: u64 = x % p;
    var b: u64 = xr;
    var i: u64 = 1;
    while (i < m) : (i += 1) {
        const next: u64 = (xr * b + p - a) % p;
        a = b;
        b = next;
    }
    return b;
}

fn chebSumMod(p: u64, m: u64) u64 {
    var acc: u64 = 0;
    var x: u64 = 0;
    while (x < p) : (x += 1) {
        acc = (acc + chebCMod(p, m, x)) % p;
    }
    return acc;
}

fn predictedChebSum(p: u64, m: u64) u64 {
    var v: i64 = 0;
    if (m % (p - 1) == 0) v -= 1;
    if (m % (p + 1) == 0) v += 1;
    return @intCast(@mod(v, @as(i64, @intCast(p))));
}

fn isPrimeSmall(n: u64) bool {
    if (n < 2) return false;
    var d: u64 = 2;
    while (d * d <= n) : (d += 1) {
        if (n % d == 0) return false;
    }
    return true;
}

extern "c" fn printf(fmt: [*:0]const u8, ...) c_int;

pub fn main() !void {
    var r3: [15]u32 = undefined;
    var r4: [15]u32 = undefined;
    var c3: [15]u64 = undefined;
    var c4: [15]u64 = undefined;

    for (1..16) |n| {
        const s3 = apStats(3, n);
        const s4 = apStats(4, n);
        if (s3.best > s4.best) return error.MonotonicityViolated;
        r3[n - 1] = s3.best;
        r4[n - 1] = s4.best;
        c3[n - 1] = s3.count;
        c4[n - 1] = s4.count;
    }

    var cheb_primes: u64 = 0;
    var cheb_pairs: u64 = 0;
    var cheb_mismatches: u64 = 0;
    var p: u64 = 3;
    while (p <= 251) : (p += 2) {
        if (!isPrimeSmall(p)) continue;
        cheb_primes += 1;
        var m: u64 = 0;
        while (m <= 2 * p + 2) : (m += 1) {
            cheb_pairs += 1;
            if (chebSumMod(p, m) != predictedChebSum(p, m)) {
                cheb_mismatches += 1;
            }
        }
    }
    if (cheb_mismatches != 0) return error.ChebyshevMismatch;

    _ = printf("{\n  \"engine\": \"zig\",\n  \"r3_1_to_15\": [");
    for (r3, 0..) |v, i| _ = printf(if (i < 14) "%u, " else "%u", v);
    _ = printf("],\n  \"r4_1_to_15\": [");
    for (r4, 0..) |v, i| _ = printf(if (i < 14) "%u, " else "%u", v);
    _ = printf("],\n  \"count3_1_to_15\": [");
    for (c3, 0..) |v, i| _ = printf(if (i < 14) "%llu, " else "%llu", v);
    _ = printf("],\n  \"count4_1_to_15\": [");
    for (c4, 0..) |v, i| _ = printf(if (i < 14) "%llu, " else "%llu", v);
    _ = printf("],\n  \"cheb_primes_checked\": %llu,\n  \"cheb_pairs_checked\": %llu,\n  \"cheb_mismatches\": %llu\n}\n", cheb_primes, cheb_pairs, cheb_mismatches);
}

test "erdos142_counterexample_and_chebyshev" {
    const s3 = apStats(3, 3);
    const s4 = apStats(4, 3);
    try std.testing.expectEqual(@as(u32, 2), s3.best);
    try std.testing.expectEqual(@as(u32, 3), s4.best);
    try std.testing.expectEqual(@as(u64, 7), s3.count);
    try std.testing.expectEqual(@as(u64, 8), s4.count);
    try std.testing.expectEqual(@as(u64, 6), chebSumMod(7, 6));
    try std.testing.expectEqual(@as(u64, 1), chebSumMod(7, 8));
}
