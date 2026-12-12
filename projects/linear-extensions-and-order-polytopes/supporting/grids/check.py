"""Small exact checks for the grid count and available-vertex identities."""
from functools import lru_cache
from itertools import product
from math import factorial


def order(m, d):
    points = list(product(range(m), repeat=d))
    index = {x:i for i,x in enumerate(points)}
    pred = [0]*len(points)
    incoming = [0]*len(points)
    outgoing = [0]*len(points)
    ranks = [0]*(d*(m-1)+1)
    for i,x in enumerate(points):
        ranks[sum(x)] += 1
        for j,t in enumerate(x):
            if t:
                u = index[x[:j]+(t-1,)+x[j+1:]]
                pred[i] |= 1 << u
                weight = t*(m-t)
                incoming[i] += weight
                outgoing[u] += weight
    for i,x in enumerate(points):
        assert outgoing[i]-incoming[i] == d*(m-1)-2*sum(x)
    assert 6*sum(incoming)==len(points)*d*(m*m-1)
    return pred, ranks


def count(pred, track=False):
    n = len(pred)
    pits = [0]*n
    @lru_cache(None)
    def back(done):
        if done.bit_count() == n:
            return 1
        return sum(back(done | (1 << i)) for i,p in enumerate(pred)
                   if (done >> i)&1==0 and not p & ~done)
    total = back(0)
    if track:
        forward = {0:1}
        for k in range(n):
            new = {}
            for done,c in forward.items():
                for i,p in enumerate(pred):
                    if (done >> i)&1==0 and not p & ~done:
                        pits[k] += c*back(done)
                        step = done | (1 << i)
                        new[step] = new.get(step,0)+c
            forward = new
        assert sum(forward.values()) == total
    back.cache_clear()
    return total, pits


def test(m,d):
    pred,ranks = order(m,d)
    n = len(pred)
    e,pits = count(pred,True)
    baseline = 1
    for r in ranks:
        baseline *= factorial(r)
    assert e>=baseline
    # Inserting one marked predecessor of v after all original predecessors
    # can be done at exactly the prefix times when v is available.
    marked = 0
    for i,p in enumerate(pred):
        lifted = pred+[p]
        lifted[i] = 1 << n
        marked += count(lifted)[0]
    assert sum(pits)==marked
    print(m,d,n,e,marked)


if __name__=="__main__":
    for m,d in [(2,2),(2,3),(2,4),(2,5),(3,3),(4,2)]:
        test(m,d)
