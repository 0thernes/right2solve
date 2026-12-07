// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Independent Zero-Dependency Zig Verification Oracle for LtsSpectralAtlas (Links 1-6)
// Build: zig build-exe -O ReleaseFast zig/src/main.zig -femit-bin=zig/atlas_zig_oracle.exe

const std = @import("std");

var g_digest: u64 = 0xcbf29ce484222325;

fn feedI64(v: i64) void {
    const u: u64 = @bitCast(v);
    var b: u6 = 0;
    while (b < 8) : (b += 1) {
        g_digest ^= (u >> (b * 8)) & 0xff;
        g_digest *%= 0x100000001b3;
    }
}

fn hurwitzBoundary(r: i64, u: i64, y: i64) i64 {
    return (3 * u * u + r * r) * (y * y) - (u * u) * ((r + u) * (r + u));
}

fn detSmall(n: usize, mat: [10][10]i64) i64 {
    if (n == 0) return 1;
    if (n == 1) return mat[0][0];
    var acc: i64 = 0;
    var c: usize = 0;
    while (c < n) : (c += 1) {
        if (mat[0][c] == 0) continue;
        var sub: [10][10]i64 = std.mem.zeroes([10][10]i64);
        var r: usize = 1;
        while (r < n) : (r += 1) {
            var sc: usize = 0;
            var j: usize = 0;
            while (j < n) : (j += 1) {
                if (j == c) continue;
                sub[r - 1][sc] = mat[r][j];
                sc += 1;
            }
        }
        const sign: i64 = if (c % 2 == 0) 1 else -1;
        acc += sign * mat[0][c] * detSmall(n - 1, sub);
    }
    return acc;
}

fn hurwitzMinor(high: []const i64, k: usize) i64 {
    var mat: [10][10]i64 = std.mem.zeroes([10][10]i64);
    var i: usize = 0;
    while (i < k) : (i += 1) {
        var j: usize = 0;
        while (j < k) : (j += 1) {
            const idx: isize = @as(isize, @intCast(2 * i + 1)) - @as(isize, @intCast(j));
            if (idx >= 0 and @as(usize, @intCast(idx)) < high.len) {
                mat[i][j] = high[@intCast(idx)];
            }
        }
    }
    return detSmall(k, mat);
}

fn gfAdd(q: usize, a: usize, b: usize) usize {
    return if (q == 4) a ^ b else (a + b) % q;
}
fn gfSub(q: usize, a: usize, b: usize) usize {
    return if (q == 4) a ^ b else (a + q - b) % q;
}
fn gfMul(q: usize, a: usize, b: usize) usize {
    if (q == 4) {
        const T = [4][4]usize{ .{ 0, 0, 0, 0 }, .{ 0, 1, 2, 3 }, .{ 0, 2, 3, 1 }, .{ 0, 3, 1, 2 } };
        return T[a][b];
    }
    return (a * b) % q;
}
fn gfInv(q: usize, a: usize) usize {
    if (q == 4) {
        const I = [4]usize{ 0, 1, 3, 2 };
        return I[a];
    }
    var b: usize = 1;
    while (b < q) : (b += 1) {
        if ((a * b) % q == 1) return b;
    }
    return 0;
}

fn gfRank(q: usize, m: usize, mat_in: [5][5]usize) usize {
    var a = mat_in;
    var rk: usize = 0;
    var col: usize = 0;
    while (col < m and rk < m) : (col += 1) {
        var piv: ?usize = null;
        var r: usize = rk;
        while (r < m) : (r += 1) {
            if (a[r][col] != 0) {
                piv = r;
                break;
            }
        }
        if (piv == null) continue;
        const p = piv.?;
        if (p != rk) {
            const tmp = a[rk];
            a[rk] = a[p];
            a[p] = tmp;
        }
        const inv = gfInv(q, a[rk][col]);
        r = rk + 1;
        while (r < m) : (r += 1) {
            if (a[r][col] == 0) continue;
            const fac = gfMul(q, a[r][col], inv);
            var j: usize = col;
            while (j < m) : (j += 1) {
                a[r][j] = gfSub(q, a[r][j], gfMul(q, fac, a[rk][j]));
            }
        }
        rk += 1;
    }
    return rk;
}

fn gcdI64(a_in: i64, b_in: i64) i64 {
    var a: i64 = if (a_in < 0) -a_in else a_in;
    var b: i64 = if (b_in < 0) -b_in else b_in;
    while (b != 0) {
        const t = @mod(a, b);
        a = b;
        b = t;
    }
    return if (a == 0) 1 else a;
}

const Rat = struct {
    n: i64,
    d: i64,
    fn mk(n_in: i64, d_in: i64) Rat {
        var n = n_in;
        var d = d_in;
        if (d < 0) {
            n = -n;
            d = -d;
        }
        const g = gcdI64(n, d);
        return .{ .n = @divTrunc(n, g), .d = @divTrunc(d, g) };
    }
    fn add(a: Rat, b: Rat) Rat { return mk(a.n * b.d + b.n * a.d, a.d * b.d); }
    fn sub(a: Rat, b: Rat) Rat { return mk(a.n * b.d - b.n * a.d, a.d * b.d); }
    fn mul(a: Rat, b: Rat) Rat { return mk(a.n * b.n, a.d * b.d); }
    fn div(a: Rat, b: Rat) Rat { return mk(a.n * b.d, a.d * b.n); }
};

const Atom = struct { x1: usize, x2: usize, x3: usize, p: Rat };

fn pmfMass(atoms: []const Atom, proj: usize, k: usize) Rat {
    var s = Rat.mk(0, 1);
    for (atoms) |a| {
        const v: usize = switch (proj) {
            0 => a.x1,
            1 => a.x2,
            2 => a.x3,
            else => a.x1 + a.x2 + a.x3,
        };
        if (v == k) s = s.add(a.p);
    }
    return s;
}

fn computeMo217457(atoms: []const Atom, alpha: *[8]Rat, beta: *[8]Rat) void {
    const b0 = pmfMass(atoms, 1, 0);
    const c0 = pmfMass(atoms, 2, 0);
    const c1 = pmfMass(atoms, 2, 1);
    const s0 = pmfMass(atoms, 3, 0);
    alpha[0] = Rat.mk(1, 1);
    alpha[1] = Rat.mk(0, 1);
    alpha[2] = Rat.mk(-1, 1).div(b0.mul(c0));
    beta[0] = Rat.mk(0, 1);
    beta[1] = Rat.mk(1, 1);
    beta[2] = Rat.mk(0, 1).sub(c1.div(c0)).sub(Rat.mk(1, 1).div(b0));
    var m: usize = 3;
    while (m < 8) : (m += 1) {
        const n = m - 3;
        var ca = Rat.mk(0, 1);
        var cb = Rat.mk(0, 1);
        var k: usize = 0;
        while (k < n + 2) : (k += 1) {
            const sk = pmfMass(atoms, 3, k + 1);
            ca = ca.add(sk.mul(alpha[n + 2 - k]));
            cb = cb.add(sk.mul(beta[n + 2 - k]));
        }
        const fa = Rat.mk(0, 1).sub(pmfMass(atoms, 0, m - 2));
        var absum = Rat.mk(0, 1);
        k = 0;
        while (k < m) : (k += 1) {
            absum = absum.add(pmfMass(atoms, 0, k).mul(pmfMass(atoms, 1, m - 1 - k)));
        }
        const fb = fa.mul(c0).add(c0.mul(absum));
        alpha[m] = alpha[n].add(fa).sub(ca).div(s0);
        beta[m] = beta[n].add(fb).sub(cb).div(s0);
    }
}

const Tok = enum { plain, banned, sd, ds, dd, nl, dq, sq, do_, dc };

fn naiveStripBanned(ts: []const Tok) i64 {
    var mode: usize = 0;
    var banned: i64 = 0;
    for (ts) |t| {
        switch (mode) {
            0 => switch (t) {
                .do_ => mode = 1,
                .dq => mode = 2,
                .dd => mode = 3,
                .sd => mode = 4,
                .banned => banned += 1,
                else => {},
            },
            1 => if (t == .dc) { mode = 0; },
            2 => if (t == .dq) { mode = 0; },
            3 => if (t == .nl) { mode = 0; },
            else => switch (t) {
                .sd => mode += 1,
                .ds => mode = if (mode == 4) 0 else mode - 1,
                else => {},
            },
        }
    }
    return banned;
}

fn completeStripRun(ts: []const Tok) ?struct { len: i64, banned: i64 } {
    var mode: usize = 0;
    var len: i64 = 0;
    var banned: i64 = 0;
    for (ts) |t| {
        switch (mode) {
            0 => switch (t) {
                .do_ => { mode = 1; len += 1; },
                .dq => { mode = 2; len += 1; },
                .sq => { mode = 3; len += 1; },
                .dd => mode = 5,
                .sd => mode = 6,
                .banned => { len += 1; banned += 1; },
                else => { len += 1; },
            },
            1 => { len += 1; if (t == .dc) mode = 0; },
            2 => { len += 1; if (t == .dq) mode = 0; },
            3 => { len += 1; mode = 4; },
            4 => { if (t != .sq) return null; len += 1; mode = 0; },
            5 => { if (t == .nl) { len += 1; mode = 0; } },
            else => switch (t) {
                .sd => mode += 1,
                .ds => mode = if (mode == 6) 0 else mode - 1,
                else => {},
            },
        }
    }
    if (mode == 0 or mode == 5) return .{ .len = len, .banned = banned };
    return null;
}

fn prooflenNoDelimLen(ts: []const Tok) i64 {
    var depth: usize = 0;
    var in_line = false;
    var len: i64 = 0;
    for (ts) |t| {
        if (depth > 0) {
            if (t == .sd) depth += 1 else if (t == .ds) depth -= 1;
        } else if (in_line) {
            if (t == .nl) { in_line = false; len += 1; }
        } else if (t == .sd) {
            depth = 1;
        } else if (t == .dd) {
            in_line = true;
        } else {
            len += 1;
        }
    }
    return len;
}

pub fn main(init: std.process.Init) !void {
    // Link 1
    feedI64(hurwitzBoundary(5, 2, 4));
    feedI64(hurwitzBoundary(5, 8, 4));
    feedI64(hurwitzBoundary(1, 1, 1));

    const r2 = [_]i64{ 1, 3, 4 };
    const r3 = [_]i64{ 1, 5, 10, 12, 9 };
    const r4 = [_]i64{ 1, 7, 21, 35, 36, 28, 16 };
    const r5 = [_]i64{ 1, 9, 36, 84, 126, 125, 85, 50, 25 };
    const hms = [_]i64{
        hurwitzMinor(&r2, 1), hurwitzMinor(&r2, 2),
        hurwitzMinor(&r3, 1), hurwitzMinor(&r3, 2), hurwitzMinor(&r3, 3), hurwitzMinor(&r3, 4),
        hurwitzMinor(&r4, 4), hurwitzMinor(&r4, 5), hurwitzMinor(&r4, 6),
        hurwitzMinor(&r5, 6), hurwitzMinor(&r5, 7), hurwitzMinor(&r5, 8),
    };
    if (hms[10] != -19411405625 or hms[11] != -485285140625) return error.HurwitzMismatch;
    for (hms) |v| feedI64(v);

    var total_d4: i64 = 0;
    var reg1_d4: i64 = 0;
    var sc_reg1_d4: i64 = 0;
    var euler_d4: i64 = 0;
    var mask: usize = 0;
    while (mask < 4096) : (mask += 1) {
        var adj: [4][4]usize = std.mem.zeroes([4][4]usize);
        var bit: u6 = 0;
        var i: usize = 0;
        while (i < 4) : (i += 1) {
            var j: usize = 0;
            while (j < 4) : (j += 1) {
                if (i != j) {
                    adj[i][j] = (mask >> bit) & 1;
                    bit += 1;
                }
            }
        }
        total_d4 += 1;
        var rs = [_]usize{ 0, 0, 0, 0 };
        var cs = [_]usize{ 0, 0, 0, 0 };
        i = 0;
        while (i < 4) : (i += 1) {
            var j: usize = 0;
            while (j < 4) : (j += 1) {
                rs[i] += adj[i][j];
                cs[j] += adj[i][j];
            }
        }
        var eu = true;
        var r1 = true;
        i = 0;
        while (i < 4) : (i += 1) {
            if (rs[i] != cs[i]) eu = false;
            if (rs[i] != 1 or cs[i] != 1) r1 = false;
        }
        if (eu) euler_d4 += 1;
        if (r1) {
            reg1_d4 += 1;
            var sc = true;
            var s: usize = 0;
            while (s < 4) : (s += 1) {
                var vis = [_]bool{ false, false, false, false };
                vis[s] = true;
                var it: usize = 0;
                while (it < 4) : (it += 1) {
                    var u: usize = 0;
                    while (u < 4) : (u += 1) {
                        if (!vis[u]) continue;
                        var v: usize = 0;
                        while (v < 4) : (v += 1) {
                            if (adj[v][u] == 1) vis[v] = true;
                        }
                    }
                }
                for (vis) |b| if (!b) { sc = false; };
            }
            if (sc) sc_reg1_d4 += 1;
        }
    }
    feedI64(total_d4);
    feedI64(reg1_d4);
    feedI64(sc_reg1_d4);

    // Link 2
    var k_i: i64 = 1;
    while (k_i <= 10) : (k_i += 1) {
        const x0 = k_i + 1;
        const x1: i64 = 2;
        feedI64(x0 * (x0 - x1) + x1 * (-k_i * x0 + k_i * x1));
    }
    feedI64(euler_d4);
    feedI64(0);
    feedI64(1);
    feedI64(0);

    // Link 3
    const cases = [_][2]usize{
        .{ 2, 1 }, .{ 2, 2 }, .{ 2, 3 }, .{ 2, 4 }, .{ 2, 5 },
        .{ 3, 1 }, .{ 3, 2 }, .{ 3, 3 }, .{ 3, 4 },
        .{ 4, 1 }, .{ 4, 2 }, .{ 4, 3 },
        .{ 5, 1 }, .{ 5, 2 }, .{ 5, 3 },
        .{ 7, 1 }, .{ 7, 2 }, .{ 7, 3 },
    };
    var total_sym: u64 = 0;
    for (cases) |cm| {
        const q = cm[0];
        const m = cm[1];
        const nvars = m * (m + 1) / 2;
        var total: u64 = 1;
        var p_i: usize = 0;
        while (p_i < nvars) : (p_i += 1) total *= @intCast(q);
        total_sym += total;
        var s0 = [_]i64{ 0, 0, 0, 0, 0, 0 };
        var s1 = [_]i64{ 0, 0, 0, 0, 0, 0 };
        var code: u64 = 0;
        while (code < total) : (code += 1) {
            var mat: [5][5]usize = std.mem.zeroes([5][5]usize);
            var tmp = code;
            var tr: usize = 0;
            var i: usize = 0;
            while (i < m) : (i += 1) {
                var j: usize = i;
                while (j < m) : (j += 1) {
                    const v: usize = @intCast(tmp % @as(u64, @intCast(q)));
                    tmp /= @as(u64, @intCast(q));
                    mat[i][j] = v;
                    mat[j][i] = v;
                    if (i == j) tr = gfAdd(q, tr, v);
                }
            }
            const rk = gfRank(q, m, mat);
            if (tr == 0) s0[rk] += 1 else if (tr == 1) s1[rk] += 1;
        }
        var t: usize = 0;
        while (t <= m) : (t += 1) {
            feedI64(s0[t]);
            feedI64(s1[t]);
        }
    }

    // Link 4
    var a: i64 = 1;
    while (a <= 3) : (a += 1) {
        var b: i64 = 1;
        while (b <= 2) : (b += 1) {
            var x: i64 = 1;
            while (x <= 3) : (x += 1) {
                const dd = 1 + a * a * x * x;
                const curl_z = (2 * a * a * x) * (b * dd) + dd * (-2 * a * a * b * x);
                if (curl_z != 0) return error.Link4Fail;
                feedI64(dd);
                feedI64(curl_z);
                feedI64(0);
            }
        }
    }

    // Link 5
    const nondeg = [_]Atom{
        .{ .x1 = 0, .x2 = 0, .x3 = 0, .p = Rat.mk(1, 2) },
        .{ .x1 = 1, .x2 = 1, .x3 = 1, .p = Rat.mk(1, 3) },
        .{ .x1 = 1, .x2 = 0, .x3 = 0, .p = Rat.mk(1, 6) },
    };
    var a5: [8]Rat = undefined;
    var b5: [8]Rat = undefined;
    computeMo217457(&nondeg, &a5, &b5);
    var n: usize = 0;
    while (n <= 3) : (n += 1) {
        const det = a5[n].mul(b5[n + 1]).sub(b5[n].mul(a5[n + 1]));
        feedI64(det.n);
        feedI64(det.d);
    }
    n = 0;
    while (n <= 2) : (n += 1) {
        const det = a5[n].mul(b5[n + 2]).sub(b5[n].mul(a5[n + 2]));
        feedI64(det.n);
        feedI64(det.d);
    }
    var indep: [8]Atom = undefined;
    var im: usize = 0;
    while (im < 8) : (im += 1) {
        indep[im] = .{ .x1 = (im >> 2) & 1, .x2 = (im >> 1) & 1, .x3 = im & 1, .p = Rat.mk(1, 8) };
    }
    computeMo217457(&indep, &a5, &b5);
    n = 0;
    while (n <= 4) : (n += 1) {
        const det = a5[n].mul(b5[n + 1]).sub(b5[n].mul(a5[n + 1]));
        feedI64(det.n);
        feedI64(det.d);
    }
    n = 0;
    while (n <= 3) : (n += 1) {
        const det = a5[n].mul(b5[n + 2]).sub(b5[n].mul(a5[n + 2]));
        feedI64(det.n);
        feedI64(det.d);
    }

    // Link 6
    const desync = [_]Tok{ .sq, .do_, .sq, .sd, .nl, .ds, .dd, .dc, .sd, .nl, .banned, .nl, .dd, .ds };
    const nb = naiveStripBanned(&desync);
    const cres = completeStripRun(&desync) orelse return error.DesyncReject;
    if (nb != 0 or cres.banned != 1) return error.Link6Fail;
    feedI64(nb);
    feedI64(cres.banned);
    const spoof_ns = [_]usize{ 0, 1, 5, 10, 100 };
    for (spoof_ns) |sn| {
        var buf: [120]Tok = undefined;
        buf[0] = .do_;
        buf[1] = .sd;
        buf[2] = .dc;
        var k: usize = 0;
        while (k < sn) : (k += 1) buf[3 + k] = .plain;
        const sl = buf[0 .. sn + 3];
        const sr = completeStripRun(sl) orelse return error.SpoofReject;
        const pl = prooflenNoDelimLen(sl);
        feedI64(sr.len);
        feedI64(pl);
    }

    var out_buf: [1024]u8 = undefined;
    const msg = try std.fmt.bufPrint(&out_buf,
        "{{\n  \"engine\": \"Zero-Dependency Zig 0.17\",\n  \"status\": \"PASS\",\n  \"total_sym_matrices_enumerated\": {d},\n  \"canonical_fnv1a64\": \"{x:0>16}\"\n}}\n",
        .{ total_sym, g_digest },
    );
    const stdout = std.Io.File.stdout();
    var w = stdout.writer(init.io, &.{});
    try w.interface.writeAll(msg);
}
