// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Independent Zig Oracle for LTS Errata E4, E5, E6 & Track B Order-Invariant FO Collapse

const std = @import("std");

const Pt2 = struct {
    x: i64,
    y: i64,
};

fn gcdU64(a_in: u64, b_in: u64) u64 {
    var a = a_in;
    var b = b_in;
    while (b != 0) {
        const t = a % b;
        a = b;
        b = t;
    }
    return a;
}

fn countP1Zeros(bound: i64) u64 {
    var cnt: u64 = 0;
    var x1: i64 = 0;
    while (x1 <= bound) : (x1 += 1) {
        if (gcdU64(0, @abs(x1)) == 1) cnt += 1;
    }
    return cnt;
}

fn countP2Zeros(bound: i64) u64 {
    var cnt: u64 = 0;
    var x1: i64 = 0;
    while (x1 <= bound) : (x1 += 1) {
        var x2: i64 = -bound;
        while (x2 <= bound) : (x2 += 1) {
            if (x1 == 0 and x2 <= 0) continue;
            if (gcdU64(@abs(x1), @abs(x2)) == 1) cnt += 1;
        }
    }
    return cnt;
}

fn orient128(a: Pt2, b: Pt2, c: Pt2) i8 {
    const dx1: i128 = @as(i128, b.x) - @as(i128, a.x);
    const dy1: i128 = @as(i128, b.y) - @as(i128, a.y);
    const dx2: i128 = @as(i128, c.x) - @as(i128, a.x);
    const dy2: i128 = @as(i128, c.y) - @as(i128, a.y);
    const cross = dx1 * dy2 - dy1 * dx2;
    if (cross > 0) return 1;
    if (cross < 0) return -1;
    return 0;
}

fn onSegCol(a: Pt2, b: Pt2, p: Pt2) bool {
    const minx = @min(a.x, b.x);
    const maxx = @max(a.x, b.x);
    const miny = @min(a.y, b.y);
    const maxy = @max(a.y, b.y);
    return p.x >= minx and p.x <= maxx and p.y >= miny and p.y <= maxy;
}

fn segIntersect(a: Pt2, b: Pt2, c: Pt2, d: Pt2) bool {
    const o1 = orient128(a, b, c);
    const o2 = orient128(a, b, d);
    const o3 = orient128(c, d, a);
    const o4 = orient128(c, d, b);
    if (o1 != o2 and o3 != o4) return true;
    if (o1 == 0 and onSegCol(a, b, c)) return true;
    if (o2 == 0 and onSegCol(a, b, d)) return true;
    if (o3 == 0 and onSegCol(c, d, a)) return true;
    if (o4 == 0 and onSegCol(c, d, b)) return true;
    return false;
}

fn checkPolygon(verts: []const Pt2, buggy: bool) bool {
    const n = verts.len;
    if (n < 3) return false;
    var i: usize = 0;
    while (i < n) : (i += 1) {
        var j: usize = 0;
        while (j < n) : (j += 1) {
            const wrap = if (buggy) (j + (1 % n) != i) else ((j + 1) % n != i);
            if (i != j and (i + 1) % n != j and wrap) {
                if (segIntersect(verts[i], verts[(i + 1) % n], verts[j], verts[(j + 1) % n]))
                    return false;
            }
        }
    }
    return true;
}

fn nextPerm(a: []usize) bool {
    if (a.len < 2) return false;
    var i: usize = a.len - 2;
    while (a[i] >= a[i + 1]) {
        if (i == 0) return false;
        i -= 1;
    }
    var j: usize = a.len - 1;
    while (a[j] <= a[i]) j -= 1;
    std.mem.swap(usize, &a[i], &a[j]);
    var l = i + 1;
    var r = a.len - 1;
    while (l < r) {
        std.mem.swap(usize, &a[l], &a[r]);
        l += 1;
        r -= 1;
    }
    return true;
}

fn evalPhiLts(m: usize, red_mask: u64, rank_of: []const usize) bool {
    var x: usize = 0;
    while (x < m) : (x += 1) {
        if (((red_mask >> @intCast(x)) & 1) == 0) continue;
        var y: usize = 0;
        while (y < m) : (y += 1) {
            if (rank_of[x] < rank_of[y]) return true;
        }
    }
    return false;
}

fn evalHasRedAndTwo(m: usize, red_mask: u64, rank_of: []const usize) bool {
    var has_red = false;
    var has_pair = false;
    var x: usize = 0;
    while (x < m) : (x += 1) {
        if (((red_mask >> @intCast(x)) & 1) == 1) has_red = true;
        var y: usize = 0;
        while (y < m) : (y += 1) {
            if (rank_of[x] < rank_of[y]) has_pair = true;
        }
    }
    return has_red and has_pair;
}

const OracleReport = struct {
    e4_p1_b10: u64,
    e4_p1_b50: u64,
    e4_p2_b10: u64,
    e5_buggy_tri: bool,
    e5_buggy_sq: bool,
    e5_fixed_tri: bool,
    e5_fixed_sq: bool,
    e5_fixed_pent: bool,
    e6_std_l0: bool,
    e6_rev_l0: bool,
    e6_std_l1: bool,
    e6_phi_inv: bool,
    track_b_profiles_total: u64,
    track_b_profiles_accepting: u64,
    track_b_exhaustive_checks: u64,
    track_b_mismatches: u64,
};

fn computeReport() OracleReport {
    const tri = [_]Pt2{ .{ .x = 0, .y = 0 }, .{ .x = 1, .y = 0 }, .{ .x = 0, .y = 1 } };
    const sq = [_]Pt2{ .{ .x = 0, .y = 0 }, .{ .x = 1, .y = 0 }, .{ .x = 1, .y = 1 }, .{ .x = 0, .y = 1 } };
    const pent = [_]Pt2{ .{ .x = 0, .y = 0 }, .{ .x = 2, .y = 0 }, .{ .x = 3, .y = 2 }, .{ .x = 1, .y = 3 }, .{ .x = -1, .y = 2 } };

    const std2 = [_]usize{ 0, 1 };
    const rev2 = [_]usize{ 1, 0 };
    const e6_std_l0 = evalPhiLts(2, 1, &std2);
    const e6_rev_l0 = evalPhiLts(2, 1, &rev2);
    const e6_std_l1 = evalPhiLts(2, 2, &std2);

    var accept: [4][4]bool = undefined;
    var accepting: u64 = 0;
    var n0: usize = 0;
    while (n0 <= 3) : (n0 += 1) {
        var n1: usize = 0;
        while (n1 <= 3) : (n1 += 1) {
            const m = n0 + n1;
            var mask: u64 = 0;
            var v: usize = n0;
            while (v < m) : (v += 1) {
                mask |= (@as(u64, 1) << @intCast(v));
            }
            const ranks = [_]usize{ 0, 1, 2, 3, 4, 5, 6, 7 };
            const val = evalHasRedAndTwo(m, mask, ranks[0..m]);
            accept[n0][n1] = val;
            if (val) accepting += 1;
        }
    }

    var total_checks: u64 = 0;
    var mismatches: u64 = 0;
    var m: usize = 0;
    while (m <= 5) : (m += 1) {
        const limit: u64 = @as(u64, 1) << @intCast(m);
        var mask: u64 = 0;
        while (mask < limit) : (mask += 1) {
            var c0: usize = 0;
            var c1: usize = 0;
            var v: usize = 0;
            while (v < m) : (v += 1) {
                if (((mask >> @intCast(v)) & 1) == 1) c1 += 1 else c0 += 1;
            }
            const compiled = accept[@min(c0, 3)][@min(c1, 3)];
            var perm = [_]usize{ 0, 1, 2, 3, 4 };
            while (true) {
                total_checks += 1;
                if (evalHasRedAndTwo(m, mask, perm[0..m]) != compiled) mismatches += 1;
                if (!nextPerm(perm[0..m])) break;
            }
        }
    }

    return .{
        .e4_p1_b10 = countP1Zeros(10),
        .e4_p1_b50 = countP1Zeros(50),
        .e4_p2_b10 = countP2Zeros(10),
        .e5_buggy_tri = checkPolygon(&tri, true),
        .e5_buggy_sq = checkPolygon(&sq, true),
        .e5_fixed_tri = checkPolygon(&tri, false),
        .e5_fixed_sq = checkPolygon(&sq, false),
        .e5_fixed_pent = checkPolygon(&pent, false),
        .e6_std_l0 = e6_std_l0,
        .e6_rev_l0 = e6_rev_l0,
        .e6_std_l1 = e6_std_l1,
        .e6_phi_inv = (e6_std_l0 == e6_rev_l0),
        .track_b_profiles_total = 16,
        .track_b_profiles_accepting = accepting,
        .track_b_exhaustive_checks = total_checks,
        .track_b_mismatches = mismatches,
    };
}

extern "c" fn printf(format: [*:0]const u8, ...) c_int;

fn bstr(b: bool) [*:0]const u8 {
    return if (b) "true" else "false";
}

pub fn main() void {
    const r = computeReport();
    _ = printf(
        "{\n" ++
            "  \"engine\": \"zig\",\n" ++
            "  \"e4_p1_b10\": %llu,\n" ++
            "  \"e4_p1_b50\": %llu,\n" ++
            "  \"e4_p2_b10\": %llu,\n" ++
            "  \"e5_buggy_tri\": %s,\n" ++
            "  \"e5_buggy_sq\": %s,\n" ++
            "  \"e5_fixed_tri\": %s,\n" ++
            "  \"e5_fixed_sq\": %s,\n" ++
            "  \"e5_fixed_pent\": %s,\n" ++
            "  \"e6_std_l0\": %s,\n" ++
            "  \"e6_rev_l0\": %s,\n" ++
            "  \"e6_std_l1\": %s,\n" ++
            "  \"e6_phi_inv\": %s,\n" ++
            "  \"track_b_profiles_total\": %llu,\n" ++
            "  \"track_b_profiles_accepting\": %llu,\n" ++
            "  \"track_b_exhaustive_checks\": %llu,\n" ++
            "  \"track_b_mismatches\": %llu\n" ++
            "}\n",
        r.e4_p1_b10,
        r.e4_p1_b50,
        r.e4_p2_b10,
        bstr(r.e5_buggy_tri),
        bstr(r.e5_buggy_sq),
        bstr(r.e5_fixed_tri),
        bstr(r.e5_fixed_sq),
        bstr(r.e5_fixed_pent),
        bstr(r.e6_std_l0),
        bstr(r.e6_rev_l0),
        bstr(r.e6_std_l1),
        bstr(r.e6_phi_inv),
        r.track_b_profiles_total,
        r.track_b_profiles_accepting,
        r.track_b_exhaustive_checks,
        r.track_b_mismatches,
    );
}

test "zig independent oracle checks E4, E5, E6, and Track B" {
    const r = computeReport();
    try std.testing.expectEqual(@as(u64, 1), r.e4_p1_b10);
    try std.testing.expectEqual(@as(u64, 1), r.e4_p1_b50);
    try std.testing.expectEqual(@as(u64, 128), r.e4_p2_b10);
    try std.testing.expect(!r.e5_buggy_tri);
    try std.testing.expect(!r.e5_buggy_sq);
    try std.testing.expect(r.e5_fixed_tri);
    try std.testing.expect(r.e5_fixed_sq);
    try std.testing.expect(r.e5_fixed_pent);
    try std.testing.expect(r.e6_std_l0);
    try std.testing.expect(!r.e6_rev_l0);
    try std.testing.expect(!r.e6_std_l1);
    try std.testing.expect(!r.e6_phi_inv);
    try std.testing.expectEqual(@as(u64, 16), r.track_b_profiles_total);
    try std.testing.expectEqual(@as(u64, 11), r.track_b_profiles_accepting);
    try std.testing.expectEqual(@as(u64, 4283), r.track_b_exhaustive_checks);
    try std.testing.expectEqual(@as(u64, 0), r.track_b_mismatches);
}
