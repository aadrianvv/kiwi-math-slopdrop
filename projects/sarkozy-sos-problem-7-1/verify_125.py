"""Exact small-budget check for exponent set {0,1,5}, Python 3."""
from itertools import combinations_with_replacement
from functools import reduce

# Terms x^j in the basis [1,x,x^2] modulo f=x^3-x^2+1.
vec = [(1, 0, 0)]
for j in range(8):
    a,b,c = vec[-1]
    vec.append((-c,a,b+c))

def forced_cover(inds, end=45):
    t = []
    for j in range(end):
        t.append(1+inds.count(j) - (t[j-1] if j>=1 else 0)
                              - (t[j-5] if j>=5 else 0))
    return t

for excess, budget, expected in [(2,66,[(1,6)]),(3,296,[(1,4,7),(3,5,8)]),
                                  (4,166,[(1,2,5,7)])]:
    fits = []
    for inds in combinations_with_replacement(range(len(vec)), excess):
        if sum(2**j for j in inds) <= budget:
            if tuple(map(sum, zip(*(vec[j] for j in inds)))) == (0,0,-1):
                fits.append(inds)
    assert fits == expected, fits
    for inds in fits:
        t = forced_cover(inds)
        if inds == (1,4,7):
            assert t[5] == -1
        else:
            assert set(t) == {0,1}
            assert all(t[j] == t[j+3] for j in range(max(inds)+1,42))
            print(excess, inds, budget, budget+35)
