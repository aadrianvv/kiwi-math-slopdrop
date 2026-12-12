"""Small exact checks of pit increments, hook ratios and block shuffling."""
from fractions import Fraction
from functools import lru_cache
from math import prod
from collections import defaultdict


def available(X, L):
    return [x for x in X if x < L and x+1 not in X]


def move(X, x):
    return X - {x} | {x+1}


def check(m):
    L = 2*m-1
    N = m*m
    start = frozenset(range(m))
    states = set()

    @lru_cache(None)
    def paths(X):
        states.add(X)
        options = available(X,L)
        return sum(paths(move(X,x)) for x in options) if options else 1

    total = paths(start)
    blocks = 0
    for X in states:
        choices = available(X,L)
        k = sum(X)-m*(m-1)//2
        for x in choices:
            Y = move(X,x)
            step = len(available(Y,L))-len(choices)
            assert step == -1+(x-1 in X)+(x+1<L and x+2 not in X)
            ratio = Fraction(L-x,N-k)*prod(Fraction(x-y+1,x-y)
                                          for y in X if y!=x)
            assert ratio == Fraction(paths(Y),paths(X))
        # All paths of at most four moves from X to each endpoint
        # have the same multiset of starts. Every isolated move may
        # be reinserted at any position in any path.
        by_endpoint = defaultdict(set)
        def record(Y, path):
            by_endpoint[Y].add(path)
            if len(path)<4:
                for x in available(Y,L):
                    record(move(Y,x),path+(x,))
        record(X,())
        for Y, ways in by_endpoint.items():
            multiset = sorted(next(iter(ways)))
            for path in ways:
                assert sorted(path)==multiset
                for j,x in enumerate(path):
                    rest = path[:j]+path[j+1:]
                    if all(abs(y-x)>2 for y in rest):
                        for i in range(len(path)):
                            assert rest[:i]+(x,)+rest[i:] in ways
                blocks += 1
    print(m,total,len(states),blocks)


if __name__=="__main__":
    for m in range(2,7):
        check(m)
