// Independent replay of Wave45_5.CatalogueReplay on the literal graph6 input.
// Build with a C++17 compiler, with assertions enabled, then pass the graph6 path.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

using Edge = std::pair<int, int>;

struct Graph {
    int n;
    std::array<std::uint16_t, 14> adjacent{};
    int entries = 0;

    explicit Graph(int order) : n(order) {}

    void add(int u, int v) {
        assert(u != v && !has(u, v));
        adjacent[u] |= 1u << v;
        adjacent[v] |= 1u << u;
        ++entries;
    }

    void del(int u, int v) {
        assert(has(u, v));
        adjacent[u] &= ~(1u << v);
        adjacent[v] &= ~(1u << u);
        --entries;
    }

    bool has(int u, int v) const {
        return (adjacent[u] >> v) & 1u;
    }

    int weight() const {
        std::array<int, 14> degree{};
        for (int u = 0; u < n; ++u) degree[u] = __builtin_popcount(adjacent[u]);
        int out = 0;
        for (int u = 0; u < n; ++u) {
            unsigned lower = adjacent[u] & ((1u << u) - 1);
            while (lower) {
                int v = __builtin_ctz(lower);
                out += std::min(degree[u], degree[v]);
                lower &= lower - 1;
            }
        }
        return out;
    }
};

Graph read_row(const std::string& row) {
    assert(!row.empty());
    int n = static_cast<unsigned char>(row.front()) - 63;
    assert(5 <= n && n <= 12);
    assert(row.size() == static_cast<std::size_t>(1 + (n * (n - 1) / 2 + 5) / 6));
    for (unsigned char c : row) assert(63 <= c && c <= 126);

    // Reverse each graph6 six-bit chunk into the little-endian mask of the
    // Lean decoder, then read each edge at j(j-1)/2+i.
    std::array<bool, 72> mask{};
    for (std::size_t j = 1; j < row.size(); ++j)
        for (int i = 0; i < 6; ++i)
            mask[6 * (j - 1) + i] = ((row[j] - 63) >> (5 - i)) & 1;
    Graph graph(n);
    for (int j = 1; j < n; ++j)
        for (int i = 0; i < j; ++i)
            if (mask[j * (j - 1) / 2 + i]) graph.add(i, j);
    assert(graph.entries == 3 * n - 6);
    return graph;
}

int main(int argc, char **argv) {
    assert(argc == 2);
    std::ifstream input(argv[1]);
    assert(input.good());
    constexpr std::array<int, 20> minimal =
        {34,38,48,49,53,60,64,69,78,82,87,93,98,103,112,117,120,127,132,137};
    constexpr std::array<int, 8> counts = {1,2,5,14,50,233,1249,7595};
    std::array<int, 13> actualCounts{};
    std::array<int, 20> actualMinimal{};
    long long deletions = 0, attachments = 0;
    int max23 = 0, max26 = 0, max29 = 0;
    for (std::string line; std::getline(input, line); ) {
        Graph base = read_row(line);
        int n = base.n;
        ++actualCounts[n];
        std::vector<Edge> edges;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (base.has(u, v)) edges.emplace_back(u, v);
        auto check = [&](const Graph& candidate) {
            ++deletions;
            const int m = candidate.entries;
            if (10 <= m && m <= 29) {
                assert(n == (m + 8) / 3);
                int score = candidate.weight();
                assert(score <= minimal[m - 10]);
                actualMinimal[m - 10] = std::max(actualMinimal[m - 10], score);
            }
        };
        check(base);
        for (int i = 0; i < static_cast<int>(edges.size()); ++i) {
            Graph first = base;
            first.del(edges[i].first, edges[i].second);
            check(first);
            for (int j = i + 1; j < static_cast<int>(edges.size()); ++j) {
                Graph second = first;
                second.del(edges[j].first, edges[j].second);
                check(second);
            }
        }
        if (n == 9 || n == 10) {
            for (int a = 0; a < n; ++a)
                for (int b = a; b < n; ++b) {
                    Graph extended = base;
                    extended.n += 2;
                    extended.add(a, n);
                    extended.add(b, n + 1);
                    int score = extended.weight();
                    ++attachments;
                    assert(extended.entries == 3 * n - 4);
                    if (n == 9) {
                        assert(score <= 103);
                        max23 = std::max(max23, score);
                    } else {
                        assert(score <= 122);
                        max26 = std::max(max26, score);
                    }
                }
        } else if (n == 11) {
            for (int a = 0; a < n; ++a) {
                Graph extended = base;
                extended.n += 2;
                extended.add(a, n);
                extended.add(n, n + 1);
                int score = extended.weight();
                ++attachments;
                assert(extended.entries == 29 && score <= 134);
                max29 = std::max(max29, score);
            }
        }
    }
    for (int n = 5; n <= 12; ++n) assert(actualCounts[n] == counts[n - 5]);
    assert(actualMinimal == minimal && max23 == 103 && max26 == 122 && max29 == 134);
    assert(deletions == 4097591 && attachments == 28804);
    std::cout << "Mask replay verified " << deletions << " deletion cases and "
              << attachments << " attachment cases in CatalogueReplay.\n";
}
