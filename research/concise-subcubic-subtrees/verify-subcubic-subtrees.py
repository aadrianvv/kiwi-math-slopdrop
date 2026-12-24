#!/usr/bin/env python3
"""Exact finite bases for inverse subtree counts, plus the logarithmic construction."""
from math import isqrt

CAT_MISSING = [2,4,5,7,8,9,12,13,14,16,18,19,20,22,23,26,27,29,30,31,33,
               35,38,39,42,43,46,48,49,50,52,54,59,60,61,64,65,68,72,75,
               77,79,81,85,89,92,93,96,100,107,118,123,124,127,143,144,
               157,164,183,191,236]
TREE_MISSING = [2,4,5,7,8,9,12,13,14,16,18,19,20,22,23,26,27,29,30,31,33,
                35,38,39,42,43,46,49,50,52,54,59,60,64,65,68,72,77,81,
                85,89,93,100,107,127]

# Bit s in dp[r] denotes a caterpillar with R=r and S=s.
limit = 4226
mask = (1 << (limit+1))-1
dp = [1]
attained = 0
for r in range(1,3659):
    bits = dp[r-1] << (r-1)
    if r % 2 == 0:
        bits |= dp[r//2-1] << (r//2)
    dp.append(bits & mask)
    attained |= dp[r] << r
assert all(dp[186] >> s & 1 for s in range(3473,4227))
assert [k for k in range(1,3659) if not attained >> k & 1] == CAT_MISSING

# At a binary root the factors of R are one plus its children's root counts.
T = [set(), {0}]
for r in range(2,237):
    D = {s+r-1 for s in T[r-1]}
    for i in range(2,isqrt(r)+1):
        if r % i == 0:
            a,b = i-1,r//i-1
            D.update(a+x+b+y for x in T[a] for y in T[b])
    T.append({s for s in D if r+s <= 236})
poss = {r+s for r in range(1,237) for s in T[r]}
assert [k for k in range(1,237) if k not in poss] == TREE_MISSING


def build(k):
    """Return a spine word for any allowed positive caterpillar count."""
    assert k >= 1 and k not in CAT_MISSING
    blocks = []
    if k < 3659:
        r = next(r for r in range(1,k+1) if dp[r] >> (k-r) & 1)
        s = k-r
    else:
        r,lo,hi = 186,3473,4226
        states = []
        while k > r+hi:
            states.append((r,lo,hi))
            r,lo,hi = 2*r+6,lo+3*r+4,hi+9*r+15
        s = k-r
        assert lo <= s <= hi
        for r,lo,hi in reversed(states):
            for word,cost in [("PPB",3*r+4),("PBPP",6*r+11),("BPPPP",9*r+15)]:
                if lo <= s-cost <= hi:
                    blocks.append(word)
                    s -= cost
                    break
            else:
                raise AssertionError
    while r:
        if s >= r-1 and dp[r-1] >> (s-r+1) & 1:
            blocks.append("P")
            s -= r-1
            r -= 1
        else:
            assert r % 2 == 0 and s >= r//2 and dp[r//2-1] >> (s-r//2) & 1
            blocks.append("B")
            s -= r//2
            r = r//2-1
    assert s == 0
    return "".join(reversed(blocks))


def independent_count(word):
    # A subtree either is a singleton off-spine leaf or meets a unique
    # nonempty spine interval, on which every incident leaf is optional.
    last = total = 0
    for ch in word:
        last = (last+1)*(2 if ch == "B" else 1)
        total += last+(ch == "B")
    return total


if __name__ == "__main__":
    for k in list(range(1,20001))+[10**100+12345,2**1000-1]:
        if k not in CAT_MISSING:
            w = build(k)
            assert independent_count(w) == k
            assert len(w)+w.count("B") <= 186+6*k.bit_length()
    print("Caterpillar and subcubic tree exceptions:",len(CAT_MISSING),
          len(TREE_MISSING))
    print("Interval, construction through 20000, and two large counts passed.")

