#include <cassert>
#include <cstdint>
#include <cstdio>
#include <array>
#include <algorithm>
using Mask = std::uint64_t;
constexpr int k = 4;

/*
 * With scaled integer domain 2,...,84, the even vertices divide by two to 1,...,42
 * and the odd vertices are 2*i+3 for 0 <= i < 41. No external solver is needed.
 */
constexpr int limit = 84, even_max = limit/2, odd_count = (limit-1)/2;
constexpr Mask all_odds = (Mask(1)<<odd_count)-1;
std::array<Mask,k> members{}, forbidden_sums{}, domain{};
std::array<int,even_max+1> even_color{};
std::array<std::array<Mask,k>,odd_count> forbid_neighbor{};
long long even_nodes=0, full_even_colorings=0, odd_nodes=0;

bool extend_odds(Mask unassigned) {
    ++odd_nodes;
    if (!unassigned) return true;
    int pos=-1, smallest=k+1;
    for (Mask scan=unassigned; scan; scan &= scan-1) {
        const int i=__builtin_ctzll(scan);
        const Mask bit=Mask(1)<<i;
        int available=0;
        for (auto mask:domain) available += (mask & bit)!=0;
        if (available==0) return false;
        if (available<smallest) smallest=available, pos=i;
        if (smallest==1) break;
    }
    const Mask bit=Mask(1)<<pos;
    for (int c=0; c<k; ++c) {
        if (!(domain[c]&bit)) continue;
        Mask saved=domain[c];
        domain[c] &= ~forbid_neighbor[pos][c];
        if (extend_odds(unassigned ^ bit)) return true;
        domain[c]=saved;
    }
    return false;
}

bool test_odds() {
    ++full_even_colorings;
    domain.fill(all_odds);
    for (auto &row:forbid_neighbor) row.fill(0);
    for (int i=0; i<odd_count; ++i) {
        const int x=2*i+3;
        if (2*x<=limit) domain[even_color[x]] &= ~(Mask(1)<<i);
        for (int j=i+1; j<odd_count; ++j) {
            const int y=2*j+3;
            auto exclude_together=[&](int c) {
                forbid_neighbor[i][c] |= Mask(1)<<j;
                forbid_neighbor[j][c] |= Mask(1)<<i;
            };
            exclude_together(even_color[(y-x)/2]);
            if (x+y<=limit) exclude_together(even_color[(x+y)/2]);
        }
    }
    return extend_odds(all_odds);
}

bool extend_evens(int x, int used) {
    ++even_nodes;
    if (x==even_max+1) return test_odds();
    const Mask bit=Mask(1)<<x;
    for (int c=0; c<std::min(used+1,k); ++c) {
        if (forbidden_sums[c] & bit) continue;
        const Mask saved_m=members[c], saved_f=forbidden_sums[c];
        even_color[x]=c;
        members[c] |= bit;
        forbidden_sums[c] |= members[c]<<x;
        if (extend_evens(x+1,std::max(used,c+1))) return true;
        members[c]=saved_m;
        forbidden_sums[c]=saved_f;
    }
    return false;
}
int main() {
    const bool sat=extend_evens(1,0);
    assert(!sat);
    assert(even_nodes==220797511 && full_even_colorings==65901);
    std::printf("UNSAT on scaled integer interval [2,84]: %lld valid canonical even colorings, all rejected (%lld odd search nodes)\n",
                 full_even_colorings, odd_nodes);
}
