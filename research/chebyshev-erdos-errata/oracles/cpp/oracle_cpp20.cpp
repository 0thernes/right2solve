// Independent C++20 verification oracle for Signed-Giuga, Mod-3 Sign-Locking, and Agoh-Giuga
// Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID 0009-0006-8168-9648)
// License: Apache-2.0
//
// Compile with: g++ -std=c++20 -O3 -Wall -Wextra -Werror oracle_cpp20.cpp -o oracle_cpp20.exe

#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

namespace {

std::vector<uint64_t> sieve_primes(size_t limit) {
    std::vector<uint8_t> is_p(limit + 1, 1);
    if (limit >= 1) {
        is_p[0] = 0;
        is_p[1] = 0;
    }
    for (size_t i = 2; i * i <= limit; ++i) {
        if (is_p[i]) {
            for (size_t j = i * i; j <= limit; j += i) {
                is_p[j] = 0;
            }
        }
    }
    std::vector<uint64_t> out;
    for (size_t i = 2; i <= limit; ++i) {
        if (is_p[i]) out.push_back(static_cast<uint64_t>(i));
    }
    return out;
}

bool is_prime_u64(uint64_t n) {
    if (n < 2) return false;
    if (n < 4) return true;
    if (n % 2 == 0 || n % 3 == 0) return false;
    for (uint64_t d = 5; d <= n / d; d += 6) {
        if (n % d == 0 || n % (d + 2) == 0) return false;
    }
    return true;
}

__uint128_t gcd_u128(__uint128_t a, __uint128_t b) {
    while (b != 0) {
        __uint128_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

}  // namespace

int main() {
    // 1. Exact rational sum for first 8 odd primes using 128-bit exact integer arithmetic
    const std::vector<uint64_t> first8{3, 5, 7, 11, 13, 17, 19, 23};
    __uint128_t num8 = 0, den8 = 1;
    for (uint64_t p : first8) {
        num8 = num8 * p + den8;
        den8 *= p;
        __uint128_t g = gcd_u128(num8, den8);
        num8 /= g;
        den8 /= g;
    }
    if (num8 != 111429982ULL || den8 != 111546435ULL) {
        std::cerr << "Exact first8 harmonic mismatch!\n";
        return 2;
    }

    // 2. Exact 5-prime Signed Primary Pseudoprime search (p_4 <= 150) & full mse-2615963 check
    auto small_p = sieve_primes(150);
    std::vector<uint64_t> odd_p;
    for (uint64_t p : small_p) {
        if (p >= 3) odd_p.push_back(p);
    }
    size_t hits5 = 0;
    size_t strong5 = 0;
    size_t killed_by_mod3_lock = 0;
    std::vector<uint64_t> first_witness;

    const size_t m = odd_p.size();
    for (size_t i0 = 0; i0 < m; ++i0) {
        const __int128 p0 = odd_p[i0];
        for (size_t i1 = i0 + 1; i1 < m; ++i1) {
            const __int128 p1 = odd_p[i1];
            for (size_t i2 = i1 + 1; i2 < m; ++i2) {
                const __int128 p2 = odd_p[i2];
                for (size_t i3 = i2 + 1; i3 < m; ++i3) {
                    const __int128 p3 = odd_p[i3];
                    const __int128 prod4 = p0 * p1 * p2 * p3;
                    const __int128 c0 = prod4 / p0;
                    const __int128 c1 = prod4 / p1;
                    const __int128 c2 = prod4 / p2;
                    const __int128 c3 = prod4 / p3;
                    for (int bits = 0; bits < 16; ++bits) {
                        const __int128 s0 = (bits & 1) ? 1 : -1;
                        const __int128 s1 = (bits & 2) ? 1 : -1;
                        const __int128 s2 = (bits & 4) ? 1 : -1;
                        const __int128 s3 = (bits & 8) ? 1 : -1;
                        const __int128 ssum = s0 * c0 + s1 * c1 + s2 * c2 + s3 * c3;
                        if (ssum == 0) continue;
                        for (__int128 s4 : {__int128(-1), __int128(1)}) {
                            const __int128 rhs = 1 - s4 * prod4;
                            if (rhs % ssum != 0) continue;
                            const __int128 p4 = rhs / ssum;
                            if (p4 <= p3 || p4 > static_cast<__int128>(UINT64_MAX)) continue;
                            const uint64_t p4u = static_cast<uint64_t>(p4);
                            if (!is_prime_u64(p4u)) continue;
                            const __int128 n = prod4 * p4;
                            const __int128 ps[5] = {p0, p1, p2, p3, p4};
                            const __int128 sg[5] = {s0, s1, s2, s3, s4};
                            bool weak_ok = true;
                            bool strong_ok = true;
                            bool mod3_lock_ok = true;
                            const bool has3 = (p0 == 3);
                            for (int k = 0; k < 5; ++k) {
                                if ((n / ps[k] - sg[k]) % ps[k] != 0) weak_ok = false;
                                if ((n - 1) % (ps[k] - sg[k]) != 0) strong_ok = false;
                                if (has3 && ps[k] > 3) {
                                    if ((ps[k] % 3 == 1 && sg[k] != -1) || (ps[k] % 3 == 2 && sg[k] != 1)) {
                                        mod3_lock_ok = false;
                                    }
                                }
                            }
                            if (weak_ok) {
                                ++hits5;
                                if (first_witness.empty()) {
                                    first_witness = {odd_p[i0], odd_p[i1], odd_p[i2], odd_p[i3], p4u};
                                }
                                if (strong_ok) ++strong5;
                                if (has3 && !mod3_lock_ok) ++killed_by_mod3_lock;
                            }
                        }
                    }
                }
            }
        }
    }

    // 3. Exact fixed-point upper bound for Agoh-Giuga 3 | n (k >= 2) up to p <= 10,000,000
    auto primes_10m = sieve_primes(10000000);
    const __uint128_t SCALE = 1000000000000000ULL;  // 10^15
    uint64_t agoh_cnt = 1;
    __uint128_t agoh_upper = (SCALE + 2) / 3;
    for (uint64_t p : primes_10m) {
        if (p > 3 && p % 3 == 2) {
            ++agoh_cnt;
            agoh_upper += (SCALE + p - 1) / p;
        }
    }
    if (agoh_upper >= 2 * SCALE) {
        std::cerr << "Unexpected sum >= 2!\n";
        return 3;
    }

    std::cout << "{\n"
              << "  \"engine\": \"cpp20_int128\",\n"
              << "  \"first8_odd_primes_sum_num\": " << static_cast<uint64_t>(num8) << ",\n"
              << "  \"first8_odd_primes_sum_den\": " << static_cast<uint64_t>(den8) << ",\n"
              << "  \"five_prime_signed_primary_count_p4_le_150\": " << hits5 << ",\n"
              << "  \"five_prime_strong_mse2615963_count\": " << strong5 << ",\n"
              << "  \"five_prime_killed_by_mod3_lock\": " << killed_by_mod3_lock << ",\n"
              << "  \"five_prime_first_witness\": [";
    for (size_t i = 0; i < first_witness.size(); ++i) {
        std::cout << first_witness[i] << (i + 1 < first_witness.size() ? ", " : "");
    }
    std::cout << "],\n"
              << "  \"agoh_mod3_primes_le_10m_count\": " << agoh_cnt << ",\n"
              << "  \"agoh_mod3_upper_scaled_1e15\": " << static_cast<uint64_t>(agoh_upper) << ",\n"
              << "  \"agoh_mod3_certified_omega_min\": " << (agoh_cnt + 1) << "\n"
              << "}\n";
    return 0;
}
