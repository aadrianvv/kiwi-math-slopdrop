#!/usr/bin/env python3
"""Exhaustive sparse-cell checks, independent of the recurrence proof."""


def check(p):
    cells = 0
    peak = 0
    for t in range(1, p+1):
        s = p//t
        total = 0
        for d in range(1, p):
            H = sum(min((d*h) % p, (-d*h) % p) < t
                    for h in range(1-s, s))
            total += H
            peak = max(peak, H)
            for c in range(p):
                # c=(a-b)/(i-j) ranges over all field elements.
                # Pairs below are exactly the (Bi, Bj) data in a cell.
                pairs = [((c+d*x) % p, (c-d*x) % p) for x in range(s)]
                for carry in (0, 1):
                    coarsened = sorted((u//t, v//t) for u, v in pairs
                                       if (u+v)//p == carry)
                    dp = []
                    for l, (_, b) in enumerate(coarsened):
                        dp.append(1+max((dp[q] for q in range(l)
                                         if coarsened[q][1] <= b),
                                        default=0))
                    assert max(dp, default=0) <= H
                    cells += 1
        assert total <= (p-1)+4*(s-1)*(t-1) <= 5*(p-1)
    print(f"p={p}: {cells} (t,d,c,carry) checks, max H={peak}")


if __name__ == "__main__":
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        check(p)

