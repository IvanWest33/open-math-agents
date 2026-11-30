// clang++ -O3 -std=c++17 recheck.cpp -lgmpxx -lgmp -o recheck
// Independent block scan. Seed each block modulo 10^128, then multiply by
// precomputed powers of 3. Only the rightmost 128 characters of the product
// carry information about the power. Recompute each remaining case by powm.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <gmpxx.h>

int main() {
    constexpr unsigned lo = 40000, hi = 1000000000, block = 39;
    constexpr std::uint64_t shortMod = 1000000000000000000ULL;
    const mpz_class three = 3;
    mpz_class modulus, deep, seed, tmp, flag, shortBase;
    mpz_ui_pow_ui(modulus.get_mpz_t(), 10, 128);
    mpz_ui_pow_ui(deep.get_mpz_t(), 10, 256);
    mpz_powm_ui(seed.get_mpz_t(), three.get_mpz_t(), lo, modulus.get_mpz_t());
    mpz_set_ui(shortBase.get_mpz_t(), shortMod);
    mpz_mod(tmp.get_mpz_t(), seed.get_mpz_t(), shortBase.get_mpz_t());
    std::uint64_t low = tmp.get_ui();
    std::array<unsigned long, block + 1> powers{1};
    for (unsigned i = 1; i <= block; ++i) powers[i] = powers[i-1] * 3;
    std::array<bool, 1000> seven{};
    for (unsigned i = 0; i < 1000; ++i)
        seven[i] = i%10 == 7 || i/10%10 == 7 || i/100 == 7;
    unsigned checked = 0;
    for (unsigned k = lo; k <= hi; k += block) {
        for (unsigned i = 0; i < block && k+i <= hi; ++i) {
            ++checked;
            auto v = low;
            low = (3 * low) % shortMod;
            bool hit = false;
            while (v && !hit) { hit = seven[v % 1000]; v /= 1000; }
            if (hit) continue;
            mpz_mul_ui(tmp.get_mpz_t(), seed.get_mpz_t(), powers[i]);
            const auto s = tmp.get_str();
            auto pos = s.rfind('7');
            if (pos != std::string::npos && s.size()-1-pos < 128) continue;
            mpz_powm_ui(flag.get_mpz_t(), three.get_mpz_t(), k+i, deep.get_mpz_t());
            const auto power = flag.get_str();
            pos = power.rfind('7');
            if (pos == std::string::npos || power.size()-1-pos < 128) return 1;
            std::cout << k+i << ' ' << power.size()-1-pos << '\n';
        }
        mpz_mul_ui(seed.get_mpz_t(), seed.get_mpz_t(), powers[block]);
        mpz_mod(seed.get_mpz_t(), seed.get_mpz_t(), modulus.get_mpz_t());
    }
    std::cerr << "checked " << checked << '\n';
    return checked != hi-lo+1;
}
