// clang++ -O3 -std=c++17 scan.cpp -o scan && ./scan
// Each limb holds 16 decimal digits, least significant limb first.
#include <array>
#include <cstdint>
#include <iostream>

constexpr std::uint64_t radix = 10000000000000000ULL;
constexpr unsigned limbs = 16;
using Suffix = std::array<std::uint64_t, limbs>;

void triple(Suffix& x) {
    std::uint64_t carry = 0;
    for (auto& limb : x) {
        const auto total = 3 * limb + carry;
        carry = (total >= radix) + (total >= 2 * radix);
        limb = total - carry * radix;
    }
}

int main() {
    constexpr unsigned lo = 40000, hi = 1000000000;
    std::array<unsigned char, 10000> first{};
    for (unsigned i = 0; i < first.size(); ++i) {
        unsigned q = i, j = 0;
        while (j < 4 && q % 10 != 7) { q /= 10; ++j; }
        first[i] = j;
    }
    Suffix x{1};
    for (unsigned k = 0; k < lo; ++k) triple(x);
    std::array<unsigned, 16 * limbs + 1> histogram{};
    for (unsigned k = lo; k <= hi; ++k, triple(x)) {
        unsigned position = 0;
        for (auto limb : x) {
            for (unsigned j = 0; j < 4; ++j) {
                auto offset = first[limb % 10000];
                position += offset;
                if (offset < 4) goto found;
                limb /= 10000;
            }
        }
        found:
        ++histogram[position];
        if (position >= 160) std::cout << "tail " << k << " " << position << '\n';
    }
    std::uint64_t checked = 0;
    for (unsigned j = 0; j < histogram.size(); ++j) {
        checked += histogram[j];
        if (histogram[j]) std::cout << "count " << j << " " << histogram[j] << '\n';
    }
    std::cout << "total " << checked << '\n';
    return checked != hi-lo+1 || histogram.back() != 0;
}
