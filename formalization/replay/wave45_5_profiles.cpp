// Independent replay of KiwiLean.Wave45_5.FiniteProfileCheck.
// Compile with a C++17 compiler and run without inputs.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>

namespace {
using Profile = std::vector<int>;
using Exceptions = std::map<Profile, int>;

constexpr std::array<int, 20> minimal_answers{
    34, 38, 48, 49, 53, 60, 64, 69, 78, 82,
    87, 93, 98, 103, 112, 117, 120, 127, 132, 137};

int planar_cap(int n) {
    return n < 3 ? n * (n - 1) / 2 : 3 * n - 6;
}

int profile_bound(int edges, const Profile& sorted) {
    int result = 0;
    // An empty high side contributes zero. Sort order lets us update the
    // high-side cardinality and degree sum after crossing a threshold.
    const int order = static_cast<int>(sorted.size());
    int high = order;
    int high_sum = 2 * edges;
    for (int threshold = 1; threshold <= edges; ++threshold) {
        while (high > 0 && sorted[high - 1] < threshold) {
            high_sum -= sorted[--high];
        }
        if (high == 0) break;
        const int low = order - high;
        int layer = std::min(planar_cap(high), high_sum / 2);
        if (low > 0) {
            const int low_sum = 2 * edges - high_sum;
            // Both degree sums are positive. Keep the last bound signed:
            // negative values are possible for nongraphical profiles.
            layer = std::min({layer, (high_sum - 1) / 2, edges - low,
                              edges - low_sum +
                                  std::min(planar_cap(low), (low_sum - 1) / 2)});
        }
        result += layer;
    }
    return result;
}

void enumerate(int edges, int remaining, int slots, int cap, Profile& prefix,
               Exceptions& exceptions, long long& checked) {
    if (slots == 0) {
        if (remaining != 0) std::abort();
        ++checked;
        const int upper = profile_bound(edges, prefix);
        if (upper > minimal_answers[edges - 10]) exceptions.emplace(prefix, upper);
        return;
    }
    // The next part is at least the mean of all remaining parts, and must
    // leave at least 1 per later slot. Both restrictions are necessary.
    const int smallest = (remaining + slots - 1) / slots;
    const int largest = std::min(cap, remaining - (slots - 1));
    for (int part = std::max(1, smallest); part <= largest; ++part) {
        prefix.push_back(part);
        enumerate(edges, remaining - part, slots - 1, part, prefix, exceptions, checked);
        prefix.pop_back();
    }
}

Exceptions expected(int edges) {
    if (edges == 23) return {{{5, 5, 5, 5, 5, 5, 5, 5, 4, 1, 1}, 104}};
    if (edges == 26) return {{{5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1, 1}, 122}};
    if (edges == 29) return {{{5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2, 1}, 138}};
    return {};
}
}  // namespace

int main() {
    long long checked = 0;
    for (int edges = 10; edges <= 29; ++edges) {
        Exceptions exceptions;
        Profile prefix;
        const int minimum_order = (edges + 8) / 3;
        for (int order = minimum_order + 1; order <= edges + 1; ++order) {
            enumerate(edges, 2 * edges, order, std::min(edges, order - 1), prefix,
                      exceptions, checked);
        }
        if (exceptions != expected(edges)) {
            std::cerr << "Unexpected larger-order residuals at " << edges << " edges\n";
            return EXIT_FAILURE;
        }
    }
    std::cout << "Checked " << checked << " larger-order profiles, with three residuals.\n";
}
