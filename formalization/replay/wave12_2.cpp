// Exact finite replay of strictness at n=12. Compile with -std=c++17 -O3.
#include <algorithm>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using Word = std::vector<int>;

Word theta(const Word& p) {
    std::vector<bool> seen(p.size());
    Word out;
    // Discover maxima in descending order and prepend their cycles.
    for (int i = int(p.size()) - 1; i >= 0; --i) {
        if (seen[i]) continue;
        Word cycle;
        for (int x = i; !seen[x]; x = p[x]) {
            seen[x] = true;
            cycle.push_back(x);
        }
        out.insert(out.begin(), cycle.begin(), cycle.end());
    }
    return out;
}

int fixedCount(int n) {
    Word p(n);
    std::iota(p.begin(), p.end(), 0);
    int count = 0;
    do {
        if (theta(theta(p)) == p) ++count;
    } while (std::next_permutation(p.begin(), p.end()));
    return count;
}

int main() {
    const std::vector<Word> atoms = {
        {0},{1,0},{2,3,1,0},{3,0,2,1},
        {5,2,6,8,3,7,4,1,0},{8,0,5,7,1,2,6,4,3},
        {2,5,10,8,6,9,3,11,7,4,1,0},{11,0,2,10,1,5,9,4,6,3,8,7}
    };
    std::vector<std::set<Word>> candidates(13);
    candidates[0].insert(Word{});
    for (int n = 1; n <= 12; ++n) {
        for (const Word& a : atoms) {
            const int k = n - int(a.size());
            if (k < 0) continue;
            for (Word p : candidates[k]) {
                for (int x : a) p.push_back(x + k);
                candidates[n].insert(p);
            }
        }
    }
    for (const Word& p : candidates[12]) {
        Word sorted = p;
        std::sort(sorted.begin(), sorted.end());
        for (int i = 0; i < 12; ++i) if (sorted.at(i) != i) return 1;
        if (theta(theta(p)) != p) return 1;
    }
    const int f11 = fixedCount(11), f10 = fixedCount(10);
    const int f8 = fixedCount(8), f3 = fixedCount(3);
    std::cout << "f(11), f(10), f(8), f(3) = " << f11 << ", " << f10
              << ", " << f8 << ", " << f3 << '\n';
    if (f11 != 502 || f10 != 271 || f8 != 78 || f3 != 3) return 1;
    const int rhs = f11 + f10 + 2*f8 + 2*f3;
    std::cout << "f(12) >= " << candidates[12].size() << ", recurrence RHS = " << rhs << '\n';
    return int(candidates[12].size()) > rhs ? 0 : 1;
}
