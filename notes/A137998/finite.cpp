#include <array>
#include <cstdint>
#include <iostream>
// Six base-10^12 limbs. Report the deepest first hit in [0, 5^12).
int main() {
    constexpr std::uint64_t radix=1000000000000ULL;
    std::array<std::uint64_t,6> x{1};
    std::array<unsigned,1000> depth{};
    for (unsigned i=0;i<1000;++i) {
        unsigned v=i, j=0;
        while(j<3 && !(278U & (1U << (v%10)))) { ++j; v/=10; }
        depth[i]=j;
    }
    unsigned maxpos=0, witness=0, exceptions=0;
    for (unsigned n=0;n<244140625;++n) {
        unsigned pos=0;
        for(auto limb:x) {
            for(unsigned j=0;j<4;++j) {
                auto z=depth[limb%1000]; pos+=z;
                if(z<3) goto found;
                limb/=1000;
            }
        }
        found:
        if(pos==72) {++exceptions; std::cout << "missing " << n << '\n';}
        else if(pos>maxpos) {maxpos=pos;witness=n;}
        std::uint64_t carry=0;
        for(auto& limb:x) {
            auto total=16*limb+carry;
            limb=total%radix; carry=total/radix;
        }
    }
    std::cout << "max position " << maxpos << " exponent " << witness << '\n';
    return exceptions!=1;
}
