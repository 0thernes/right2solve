// SPDX-License-Identifier: Apache-2.0
// Independent Zig 0.17.0 verification oracle for lts-forensic-errata-frontier.
// Verifies:
// 1. E9 (mo-137989): W_4(p) mod p for all primes p <= 2000.
// 2. E5 (wiki.lefttosolve.com): All 9 euler_mersenne mod-3 vacuity quadratics across n = 0..10000.
// 3. E6 (oeis-a161323): Exhaustive verification that every odd n <= 50000 with n % 4 == 3 has 4 | sigma(n).

const std = @import("std");

extern "c" fn puts(s: [*:0]const u8) c_int;

fn isPrime(n: u64) bool {
    if (n < 2) return false;
    if (n == 2 or n == 3) return true;
    if (n % 2 == 0 or n % 3 == 0) return false;
    var d: u64 = 5;
    while (d * d <= n) : (d += 6) {
        if (n % d == 0 or n % (d + 2) == 0) return false;
    }
    return true;
}

fn modPow(base_in: u64, exp_in: u64, m: u64) u64 {
    var base: u128 = @as(u128, base_in % m);
    var exp: u64 = exp_in;
    var res: u128 = 1 % m;
    const mod128: u128 = @as(u128, m);
    while (exp > 0) : (exp >>= 1) {
        if ((exp & 1) == 1) res = (res * base) % mod128;
        base = (base * base) % mod128;
    }
    return @intCast(res);
}

fn computeW4ModP(p: u64, row: []u64) u64 {
    const pm: usize = @intCast(p);
    @memset(row[0..pm], 0);
    row[0] = 1;
    var total: u128 = 0;
    const mod128: u128 = @as(u128, p);
    var s: usize = 1;
    while (s < pm) : (s += 1) {
        var k: usize = s;
        while (k >= 1) : (k -= 1) {
            var v = row[k] + row[k - 1];
            if (v >= p) v -= p;
            row[k] = v;
        }
        var f4: u128 = 0;
        for (row[0 .. s + 1]) |c| {
            const c128: u128 = @as(u128, c);
            const c2 = (c128 * c128) % mod128;
            const c4 = (c2 * c2) % mod128;
            f4 += c4;
            if (f4 >= mod128) f4 -= mod128;
        }
        const inv: u128 = @as(u128, modPow(@intCast(s), p - 2, p));
        const inv2 = (inv * inv) % mod128;
        total = (total + inv2 * f4) % mod128;
    }
    return @intCast(total);
}

fn sigmaDivisibleBy4ForOdd3Mod4(n: u64) bool {
    var rem = n;
    var sig_mod4: u64 = 1;
    var d: u64 = 3;
    while (d * d <= rem) : (d += 2) {
        if (rem % d == 0) {
            var pp: u64 = 1;
            var s_loc: u64 = 1;
            while (rem % d == 0) {
                rem /= d;
                pp = (pp * (d % 4)) % 4;
                s_loc = (s_loc + pp) % 4;
            }
            sig_mod4 = (sig_mod4 * s_loc) % 4;
        }
    }
    if (rem > 1) {
        sig_mod4 = (sig_mod4 * ((1 + (rem % 4)) % 4)) % 4;
    }
    return sig_mod4 == 0;
}

pub fn main() !void {
    var row_buf: [2048]u64 = undefined;
    var vanishing: [64]u64 = undefined;
    var v_count: usize = 0;
    var primes_count: usize = 0;
    var small_w4_p: [15]u64 = undefined;
    var small_w4_v: [15]u64 = undefined;

    var p: u64 = 2;
    while (p <= 2000) : (p += 1) {
        if (isPrime(p)) {
            const w = computeW4ModP(p, row_buf[0..]);
            if (primes_count < 15) {
                small_w4_p[primes_count] = p;
                small_w4_v[primes_count] = w;
            }
            if (w == 0) {
                vanishing[v_count] = p;
                v_count += 1;
            }
            primes_count += 1;
        }
    }

    const ms = [_]u64{ 1, 3, 4, 5, 6, 7, 8, 9, 11 };
    var ring_ok = true;
    for (ms) |m| {
        const forbidden: u64 = if (m % 3 == 0) 1 else 2;
        var n: u64 = 0;
        while (n < 10_000) : (n += 1) {
            const val = 2 * n * n + (8 * m + 2) * n + (4 * m - 1);
            if (val % 3 == forbidden or val % 4 != 3) ring_ok = false;
        }
    }

    var euler1747_ok = true;
    var odd3: u64 = 3;
    var odd3_count: u64 = 0;
    while (odd3 <= 50_000) : (odd3 += 4) {
        if (!sigmaDivisibleBy4ForOdd3Mod4(odd3)) euler1747_ok = false;
        odd3_count += 1;
    }

    var out_buf: [8192]u8 = undefined;
    var pos: usize = 0;
    const s0 = try std.fmt.bufPrint(out_buf[pos..], "{{\n  \"oracle\": \"zig-audit-1.0.0\",\n  \"max_prime\": 2000,\n  \"primes_scanned\": {d},\n  \"w4_vanishing_primes\": [", .{primes_count});
    pos += s0.len;
    for (vanishing[0..v_count], 0..) |vp, i| {
        if (i > 0) {
            const sc = try std.fmt.bufPrint(out_buf[pos..], ", ", .{});
            pos += sc.len;
        }
        const sv = try std.fmt.bufPrint(out_buf[pos..], "{d}", .{vp});
        pos += sv.len;
    }
    const s1 = try std.fmt.bufPrint(out_buf[pos..], "],\n  \"w4_small_primes\": {{\n", .{});
    pos += s1.len;
    for (0..15) |i| {
        const comma: []const u8 = if (i + 1 < 15) "," else "";
        const sp = try std.fmt.bufPrint(out_buf[pos..], "    \"{d}\": {d}{s}\n", .{ small_w4_p[i], small_w4_v[i], comma });
        pos += sp.len;
    }
    const s2 = try std.fmt.bufPrint(out_buf[pos..], "  }},\n  \"mod3_ring_9_all_ok\": {s},\n  \"euler1747_checked_3mod4_count\": {d},\n  \"euler1747_all_ok\": {s}\n}}", .{
        if (ring_ok) "true" else "false",
        odd3_count,
        if (euler1747_ok) "true" else "false",
    });
    pos += s2.len;
    out_buf[pos] = 0;
    _ = puts(@ptrCast(&out_buf));
}
