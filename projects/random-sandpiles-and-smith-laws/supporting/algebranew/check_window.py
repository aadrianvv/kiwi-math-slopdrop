"""Small exact checks for window.md. Python 3, no dependencies.

Compare direct Laplacian enumeration, Fourier inversion over C_2 and the
isolated-set deletion identity. These checks do not test limiting estimates.
"""
from itertools import combinations, product
from math import comb


def graphs(n, edges, den):
    # Each retained edge has probability 1/den. Work with integer numerators.
    totals = [0] * 4
    for flags in product((0, 1), repeat=len(edges)):
        rows = [0] * n
        covered = 0
        for bit, (i, j) in zip(flags, edges):
            if bit:
                both = (1 << i) | (1 << j)
                covered |= both
                rows[i] ^= both
                rows[j] ^= both
        pivots = {}
        for row in rows:
            while row:
                lead = row.bit_length()
                if lead not in pivots:
                    pivots[lead] = row
                    break
                row ^= pivots[lead]
        hom = 1 << (n - 1 - len(pivots))
        isolated = n - covered.bit_count()
        weight = (den - 1) ** (len(edges) - sum(flags))
        for r in range(len(totals)):
            totals[r] += weight * hom * comb(isolated, r)
    return totals


def check(n, edges, den):
    direct = graphs(n, edges, den)
    fourier = 0
    for x in product(range(4), repeat=n):
        conflicts = sum((x[i] ^ x[j]) == 3 for i, j in edges)
        fourier += den ** (len(edges) - conflicts) * (den - 2) ** conflicts
    assert fourier == direct[0] * 2 ** (n + 1)
    for r in range(1, 4):
        total = 0
        for isolated in combinations(range(n), r):
            remaining = [v for v in range(n) if v not in isolated]
            sub = [(remaining.index(i), remaining.index(j)) for i, j in edges
                   if i in remaining and j in remaining]
            total += ((den - 1) ** (len(edges) - len(sub)) * 2 ** r
                      * graphs(n - r, sub, den)[0])
        assert total == direct[r]


if __name__ == "__main__":
    for n in (4, 5, 6):
        complete = list(combinations(range(n), 2))
        for host in (complete, [(i, j) for i, j in complete if i // 2 != j // 2]):
            for den in (2, 3, 5):
                check(n, host, den)
    print("18 exact Fourier and 54 weighted isolation checks passed")
