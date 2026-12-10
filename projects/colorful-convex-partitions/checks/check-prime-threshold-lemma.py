"""SANITY-ONLY check of the arithmetic threshold lemma in 02-prime-groups.md.

Not used by the proof (the lemma has a complete written proof).  Independent
implementation of the greedy construction with exact rational arithmetic.

For each (PMAX, RMAX, SLACK) in GRID: every prime p <= PMAX, every r in 2..RMAX and every multiset of light stocks
1 <= c_i <= p-1 with S = sum c_i in [p*r, p*r + SLACK], it builds the thresholds
h_i = c_i / x_i by the greedy rule of the lemma and checks
  (1) sum_i (ceil(c_i/h_i) - 1) <= r(p-1),
  (2) the sum of the r-1 largest h_i - 1 is at most j/p, j = S - p r,
  (3) every column cap b_i = ceil(c_i/h_i) - 1 is < p and every h_i >= 1,
and the consequence used in the proof: a cell with light mass S/p, all light masses
x_i <= h_i and at most r-1 of them above 1 has capped light mass sum min(x_i,1) >= r
(the worst case puts x_i = h_i on the r-1 largest thresholds).
Standard library only.  Usage: python3 check-prime-threshold-lemma.py
"""
from fractions import Fraction as Fr
from math import ceil

GRID = [(11, 3, 8), (7, 5, 6)]  # (largest prime, largest r, largest slack j)


def primes(n):
    return [q for q in range(2, n + 1) if all(q % s for s in range(2, q))]


def multisets(lo, hi, total_lo, total_hi, prefix=()):
    """Nonincreasing tuples with entries in [lo,hi] and sum in [total_lo,total_hi]."""
    s = sum(prefix)
    if total_lo <= s <= total_hi and prefix:
        yield prefix
    top = prefix[-1] if prefix else hi
    for c in range(min(top, hi), lo - 1, -1):
        if s + c <= total_hi:
            yield from multisets(lo, hi, total_lo, total_hi, prefix + (c,))


def greedy(c, p, r):
    x = list(c)
    target = r * (p - 1) + len(c)
    while sum(x) > target:
        cand = [(Fr(c[i], x[i] - 1) - 1, i) for i in range(len(c)) if x[i] > 1]
        _, i = min(cand)
        x[i] -= 1
    return x


def main():
    cases = 0
    for PMAX, RMAX, SLACK in GRID:
      for p in primes(PMAX):
        for r in range(2, RMAX + 1):
            for c in multisets(1, p - 1, p * r, p * r + SLACK):
                S = sum(c)
                j = S - p * r
                x = greedy(c, p, r)
                h = [Fr(ci, xi) for ci, xi in zip(c, x)]
                caps = [ceil(Fr(ci) / hi) - 1 for ci, hi in zip(c, h)]
                assert caps == [xi - 1 for xi in x]
                assert all(hi >= 1 for hi in h) and all(b < p for b in caps)
                assert sum(caps) <= r * (p - 1), (p, r, c)
                top = sorted((hi - 1 for hi in h), reverse=True)[: r - 1]
                assert p * sum(top) <= j, (p, r, c, h)
                assert Fr(S, p) - sum(top) >= r
                cases += 1
    print(f"threshold lemma verified on {cases} stock profiles, grid {GRID}")


if __name__ == "__main__":
    main()
