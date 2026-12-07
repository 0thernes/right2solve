// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Independent ISO C++20 differential verification oracle (`-std=c++20 -O2 -Wall -Wextra -Werror`).

#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

namespace {

constexpr double kPi = 3.14159265358979323846264338327950288;

struct Rat {
    std::int64_t num{0};
    std::int64_t den{1};

    constexpr Rat(std::int64_t n = 0, std::int64_t d = 1) {
        if (d < 0) {
            n = -n;
            d = -d;
        }
        const std::int64_t g = std::gcd(n < 0 ? -n : n, d);
        num = n / g;
        den = d / g;
    }

    constexpr Rat operator+(Rat o) const { return Rat(num * o.den + o.num * den, den * o.den); }
    constexpr Rat operator-(Rat o) const { return Rat(num * o.den - o.num * den, den * o.den); }
    constexpr Rat operator*(Rat o) const { return Rat(num * o.num, den * o.den); }
    constexpr Rat operator/(Rat o) const { return Rat(num * o.den, den * o.num); }
    constexpr bool operator==(const Rat& o) const = default;
};

constexpr bool verify_c4_eigenvector() {
    constexpr std::array<std::int64_t, 8> vr{0, 1, 0, -1, 1, 0, -1, 0};
    constexpr std::array<std::int64_t, 8> vi{-1, 0, 1, 0, 0, 1, 0, -1};
    std::array<std::int64_t, 8> mr{};
    std::array<std::int64_t, 8> mi{};
    for (std::size_t i = 0; i < 4; ++i) {
        const std::size_t prev = (i + 3) % 4;
        mr[i] = (vr[i] - vr[prev]) - vr[prev + 4];
        mi[i] = (vi[i] - vi[prev]) - vi[prev + 4];
        mr[i + 4] = (vr[prev] - vr[i]) + vr[i + 4];
        mi[i + 4] = (vi[prev] - vi[i]) + vi[i + 4];
    }
    for (std::size_t i = 0; i < 8; ++i) {
        if (mr[i] != -vi[i] || mi[i] != vr[i]) return false;
    }
    return true;
}

static_assert(verify_c4_eigenvector(), "Compile-time C_4 eigenvector check failed");

double cycle_min_re(int n) {
    double best = 1e30;
    for (int k = 1; k < n; ++k) {
        const double th = 2.0 * kPi * static_cast<double>(k) / static_cast<double>(n);
        const double c = std::cos(th);
        const double s = std::sin(th);
        const double dr = 4.0 * c - 3.0 * (c * c - s * s);
        const double di = 4.0 * s - 3.0 * (2.0 * c * s);
        const double r = std::hypot(dr, di);
        const double sr = std::sqrt(std::max(0.0, 0.5 * (r + dr)));
        best = std::min(best, 0.5 * ((2.0 - c) - sr));
    }
    return best;
}

std::uint64_t count_sym2_mod(std::uint64_t p, int target_rank, std::uint64_t tr) {
    tr %= p;
    std::uint64_t cnt = 0;
    for (std::uint64_t a = 0; a < p; ++a) {
        const std::uint64_t d = (tr + p - a) % p;
        for (std::uint64_t b = 0; b < p; ++b) {
            int rk = 0;
            if (a != 0 || b != 0 || d != 0) {
                const std::uint64_t det = ((a * d) % p + p - (b * b) % p) % p;
                rk = det == 0 ? 1 : 2;
            }
            if (rk == target_rank) ++cnt;
        }
    }
    return cnt;
}

std::uint64_t lpf(std::uint64_t n) {
    std::uint64_t g = 1;
    while ((n % 2) == 0) {
        g = 2;
        n /= 2;
    }
    for (std::uint64_t d = 3; d * d <= n; d += 2) {
        while ((n % d) == 0) {
            g = d;
            n /= d;
        }
    }
    if (n > 1) g = n;
    return g;
}

std::uint64_t a357127(std::uint64_t n) {
    const std::uint64_t p = std::max(lpf(n - 1), lpf(n * n + n + 1));
    return p > n ? p : 1;
}

constexpr bool verify_mo217457() {
    constexpr Rat m0(1, 4), m1(3, 4), z(0, 1);
    std::array<Rat, 12> alpha{};
    std::array<Rat, 12> beta{};
    alpha[0] = Rat(1);
    alpha[1] = z;
    alpha[2] = Rat(-16);
    beta[0] = z;
    beta[1] = Rat(1);
    beta[2] = Rat(-7);

    for (std::size_t n = 0; n < 9; ++n) {
        const std::size_t idx = n + 3;
        const Rat ma = (idx - 2 == 0) ? m0 : ((idx - 2 == 1) ? m1 : z);
        const Rat fa = z - ma;
        Rat conv = z;
        for (std::size_t k = 0; k < idx; ++k) {
            const Rat ak = (k == 0) ? m0 : ((k == 1) ? m1 : z);
            const std::size_t j = idx - 1 - k;
            const Rat bj = (j == 0) ? m0 : ((j == 1) ? m1 : z);
            conv = conv + ak * bj;
        }
        const Rat fb = fa * m0 + m0 * conv;
        Rat sa = z, sb = z;
        for (std::size_t k = 0; k < n + 2; ++k) {
            const Rat sk = (k + 1 == 3) ? m1 : z;
            sa = sa + sk * alpha[n + 2 - k];
            sb = sb + sk * beta[n + 2 - k];
        }
        alpha[idx] = (alpha[n] + fa - sa) / m0;
        beta[idx] = (beta[n] + fb - sb) / m0;
    }

    constexpr std::array<std::int64_t, 6> exp_d1{1, 16, 10, 1, 16, 10};
    constexpr std::array<std::int64_t, 4> exp_d2{-7, -1, -16, -10};
    for (std::size_t n = 0; n < 6; ++n) {
        if ((alpha[n] * beta[n + 1] - beta[n] * alpha[n + 1]) != Rat(exp_d1[n])) return false;
    }
    for (std::size_t n = 0; n < 4; ++n) {
        if ((alpha[n] * beta[n + 2] - beta[n] * alpha[n + 2]) != Rat(exp_d2[n])) return false;
    }
    return true;
}

static_assert(verify_mo217457(), "Compile-time MO-217457 period-3 check failed");

constexpr std::pair<int, int> verify_w5_ame6() {
    constexpr std::array<std::pair<unsigned, unsigned>, 10> edges{{
        {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0},
        {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5},
    }};
    std::array<int, 64> amp{};
    for (unsigned x = 0; x < 64; ++x) {
        unsigned par = 0;
        for (const auto& [u, v] : edges) {
            par ^= ((x >> u) & 1U) & ((x >> v) & 1U);
        }
        amp[x] = par == 0 ? 1 : -1;
    }

    int cuts_ok = 0;
    for (unsigned a = 0; a < 6; ++a) {
        for (unsigned b = a + 1; b < 6; ++b) {
            for (unsigned c = b + 1; c < 6; ++c) {
                const std::array<unsigned, 3> s{a, b, c};
                std::array<unsigned, 3> sc{};
                std::size_t k = 0;
                for (unsigned q = 0; q < 6; ++q) {
                    if (q != a && q != b && q != c) sc[k++] = q;
                }
                bool perfect = true;
                int scaled_purity = 0;
                for (unsigned u = 0; u < 8; ++u) {
                    for (unsigned w = 0; w < 8; ++w) {
                        int g = 0;
                        for (unsigned v = 0; v < 8; ++v) {
                            unsigned xu = 0, xw = 0;
                            for (unsigned bit = 0; bit < 3; ++bit) {
                                if ((u >> bit) & 1U) xu |= (1U << s[bit]);
                                if ((w >> bit) & 1U) xw |= (1U << s[bit]);
                                if ((v >> bit) & 1U) {
                                    xu |= (1U << sc[bit]);
                                    xw |= (1U << sc[bit]);
                                }
                            }
                            g += amp[xu] * amp[xw];
                        }
                        scaled_purity += g * g;
                        if (g != (u == w ? 8 : 0)) perfect = false;
                    }
                }
                if (perfect && scaled_purity == 512) ++cuts_ok;
            }
        }
    }

    int paulis_ok = 0;
    for (unsigned xm = 0; xm < 64; ++xm) {
        for (unsigned zm = 0; zm < 64; ++zm) {
            const int wt = std::popcount(xm | zm);
            if (wt >= 1 && wt <= 3) {
                int sum = 0;
                for (unsigned x = 0; x < 64; ++x) {
                    const int sign = (std::popcount(x & zm) & 1) == 0 ? 1 : -1;
                    sum += amp[x] * amp[x ^ xm] * sign;
                }
                if (sum == 0) ++paulis_ok;
            }
        }
    }
    return {cuts_ok, paulis_ok};
}

constexpr auto kW5CompileTime = verify_w5_ame6();
static_assert(kW5CompileTime.first == 20 && kW5CompileTime.second == 693,
              "Compile-time constexpr W_5 AME(6,2) verification failed!");

}  // namespace

int main() {
    bool phase_ok = cycle_min_re(2) > 0.0 && cycle_min_re(3) > 0.0 &&
                    std::fabs(cycle_min_re(4)) < 1e-12;
    for (int n = 5; n <= 20; ++n) {
        if (cycle_min_re(n) >= 0.0) phase_ok = false;
    }

    bool mo298_ok = count_sym2_mod(2, 1, 0) == 1 && count_sym2_mod(2, 1, 1) == 2 &&
                    count_sym2_mod(5, 2, 0) == 16 && count_sym2_mod(5, 2, 1) == 21;
    for (std::uint64_t p : {3ULL, 7ULL, 11ULL, 19ULL, 23ULL, 31ULL}) {
        if (count_sym2_mod(p, 1, 0) != 0 || count_sym2_mod(p, 1, 1) != p + 1) mo298_ok = false;
    }

    std::uint64_t conj1_fail = 0, conj2_ce = 0;
    for (std::uint64_t n = 2; n <= 5000; ++n) {
        const std::uint64_t p = a357127(n);
        if (p > 1) {
            const std::uint64_t m = p - n - 1;
            if (m < 2 || a357127(m) != p) ++conj1_fail;
            if (n < m) {
                const std::uint64_t qn = n * n + n + 1;
                const std::uint64_t qm = m * m + m + 1;
                const std::uint64_t g = std::gcd(qn, qm);
                if (g != p * std::gcd(qn / p, m - n)) ++conj1_fail;
                if (g != p) ++conj2_ce;
            }
        }
    }
    const bool a357_ok = (conj1_fail == 0 && conj2_ce == 206);
    const bool all_ok = verify_c4_eigenvector() && phase_ok && mo298_ok && a357_ok &&
                        verify_mo217457() && kW5CompileTime.first == 20 &&
                        kW5CompileTime.second == 693;

    std::cout << "{\"engine\":\"cpp20-constexpr\",\"constexpr_c4\":true,\"constexpr_mo217457\":true,"
              << "\"constexpr_w5_cuts\":" << kW5CompileTime.first
              << ",\"constexpr_w5_paulis\":" << kW5CompileTime.second
              << ",\"phase_ok\":" << (phase_ok ? "true" : "false")
              << ",\"mo298064_ok\":" << (mo298_ok ? "true" : "false")
              << ",\"a357127_conj2_ce\":" << conj2_ce
              << ",\"all_passed\":" << (all_ok ? "true" : "false") << "}\n";
    return all_ok ? 0 : 1;
}
