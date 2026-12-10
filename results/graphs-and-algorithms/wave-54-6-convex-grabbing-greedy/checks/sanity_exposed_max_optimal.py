#!/usr/bin/env python3
"""SANITY-ONLY check for Wave 54.6 (every exposed red cherry is optimal).

Independent brute force (verification campaign, 2026-12), standard library
only, exact integer arithmetic.  For random point sets in general position
with integer coordinates it computes the exact minimax value of the convex
grabbing game and checks:

  (a) binary weights (red = 1, green = 0): from every reachable position
      that has an exposed red point, EVERY exposed red move is optimal
      (Dvorak-Nicholson Conjecture 23, hence Conjecture 22);
  (b) arbitrary integer weights: whenever an exposed point carries the
      maximum weight among all remaining points, taking it is optimal
      (the abstract inequality of PROOF.md);
  (c) control: with arbitrary weights an exposed point that is only the
      heaviest *exposed* point (not the global maximum) need not be optimal
      -- the script reports how often this fails, to show the test has teeth.
"""
import random
from functools import lru_cache


def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def in_triangle(p, a, b, c):
    d1, d2, d3 = orient(a, b, p), orient(b, c, p), orient(c, a, p)
    return (d1 > 0 and d2 > 0 and d3 > 0) or (d1 < 0 and d2 < 0 and d3 < 0)


def general_position(pts):
    n = len(pts)
    for i in range(n):
        for j in range(i + 1, n):
            if pts[i] == pts[j]:
                return False
            for k in range(j + 1, n):
                if orient(pts[i], pts[j], pts[k]) == 0:
                    return False
    return True


def make_game(pts, w):
    n = len(pts)

    def exposed(mask):
        idx = [i for i in range(n) if mask >> i & 1]
        out = []
        for p in idx:
            others = [q for q in idx if q != p]
            # in general position, p is in conv(others) iff it lies in a triangle of others
            inside = any(in_triangle(pts[p], pts[a], pts[b], pts[c])
                         for x, a in enumerate(others)
                         for y, b in enumerate(others[x + 1:], x + 1)
                         for c in others[y + 1:])
            if not inside:
                out.append(p)
        return out

    @lru_cache(maxsize=None)
    def ex(mask):
        return tuple(exposed(mask))

    @lru_cache(maxsize=None)
    def F(mask):  # value for the player to move: own total minus opponent's
        if mask == 0:
            return 0
        return max(w[v] - F(mask & ~(1 << v)) for v in ex(mask))

    return ex, F


def run(trials, rng):
    checked_a = checked_b = control_fail = control_total = 0
    for _ in range(trials):
        n = rng.randint(3, 9)
        while True:
            pts = [(rng.randint(-30, 30), rng.randint(-30, 30)) for _ in range(n)]
            if general_position(pts):
                break
        for mode in ("binary", "integer"):
            w = [rng.randint(0, 1) for _ in range(n)] if mode == "binary" else [rng.randint(-5, 9) for _ in range(n)]
            ex, F = make_game(pts, w)
            for mask in range(1, 1 << n):
                moves = ex(mask)
                val = F(mask)
                remaining = [i for i in range(n) if mask >> i & 1]
                M = max(w[i] for i in remaining)
                for u in moves:
                    opt = (w[u] - F(mask & ~(1 << u)) == val)
                    if w[u] == M:
                        assert opt, (pts, w, mask, u)
                        if mode == "binary" and w[u] == 1:
                            checked_a += 1
                        else:
                            checked_b += 1
                if mode == "integer":
                    me = max(w[u] for u in moves)
                    if me < M:
                        for u in moves:
                            if w[u] == me:
                                control_total += 1
                                if w[u] - F(mask & ~(1 << u)) != val:
                                    control_fail += 1
    return checked_a, checked_b, control_fail, control_total


def main():
    rng = random.Random(54_6_2026)
    a, b, cf, ct = run(150, rng)
    print(f"(a) exposed-red moves checked optimal: {a}")
    print(f"(b) exposed global-maximum moves checked optimal (other weights): {b}")
    print(f"(c) control: heaviest-exposed-but-not-global-max moves non-optimal in {cf} of {ct} cases")
    assert a > 0 and b > 0 and cf > 0
    print("SANITY-ONLY check passed")


if __name__ == "__main__":
    main()
