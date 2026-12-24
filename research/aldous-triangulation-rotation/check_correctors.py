#!/usr/bin/env python3
"""Exact finite checks of the corrected-spine identities with rational inputs.

These are checks of the algebra, not a proof of the analytic bounds.
U is chosen rational in (0,1] because identities (4)-(6) hold for every U;
the theorem's exponential choice is needed for inequalities only.
"""
from functools import lru_cache as memo
from fractions import Fraction as Q
from math import comb
from check import ordered, leaves, h, paths, at, put, spine


@memo(None)
def size(x):
    return leaves(x).bit_count()


@memo(None)
def g(x):
    # Positive, invariant under child exchanges, not a size statistic.
    if type(x) is int:
        return Q(2, 3)
    a, b = x
    return (g(a)+g(b)) / 2 + Q(1, size(a)*size(b))


@memo(None)
def u(x):
    return 1/(1+g(x))


@memo(None)
def f(x):
    m = size(x)
    return (Q(min(m, 2), 2)+Q(min(m, 8), 3))/2


def defect(fn, x, y):
    return fn(x)+fn(y)-fn((x,y))


@memo(None)
def r(x):
    if type(x) is int:
        return Q(0)
    a, b = x
    return defect(f,a,b) + u(a)*r(b)+u(b)*r(a)


@memo(None)
def v(x):
    return f(x)+r(x)


@memo(None)
def changes(x):
    out = []
    for p in paths(x):
        if type(at(x, p)) is int:
            continue
        a, b = at(x,p)
        c = at(x,p[:-1]+(1-p[-1],))
        for i,j in [(a,b),(b,a)]:
            out.append((len(p), put(x,p[:-1],(i,(j,c)))))
    return tuple(out)


@memo(None)
def costs(x):
    jv = ju = mixed = Q(0)
    for _, y in changes(x):
        dv, du = v(y)-v(x), u(y)-u(x)
        jv += dv*dv
        ju += du*du
        mixed += dv*du
    return jv,ju,mixed


def assoc(a,b,c):
    return (-(1-u(c))*defect(f,a,b)+(1-u(a))*defect(f,b,c)
            +(u(b)*u(c)-u((b,c)))*r(a)
            +(u((a,b))-u(a)*u(b))*r(c))


def audit(x):
    if type(x) is int:
        return 0
    a,b=x
    assert defect(v,a,b)==(1-u(b))*r(a)+(1-u(a))*r(b)
    predicted=Q(0)
    count=0
    for s,t in [(a,b),(b,a)]:
        if type(s) is tuple:
            for i,j in [s,s[::-1]]:
                delta=v(x)-v((i,(j,t)))
                assert delta==assoc(i,j,t)
                predicted+=delta**2
                count+=1
        jv,ju,mixed=costs(s)
        predicted+=u(t)**2*jv+r(t)**2*ju+2*u(t)*r(t)*mixed
        for _,w in changes(s):
            assert (v((w,t))-v(x)==u(t)*(v(w)-v(s))+r(t)*(u(w)-u(s)))
            count+=1
    assert predicted==costs(x)[0]
    assert count==2*(size(x)-2)
    return count


@memo(None)
def sides(x,mark):
    if type(x) is int:
        return ()
    k=int(bool(leaves(x[1])&(1<<mark)))
    return (x[1-k],)+sides(x[k],mark)


def check(N):
    forest=ordered(N+1)
    count=0
    by_mark=[Q(0)]*(N+1)
    order_pairs=merge=inside=Q(0)
    for x in forest:
        count+=audit(x)
        for a in range(N+1):
            s=sides(x,a)
            assert tuple(map(size,s))==spine(x,a)
            y=sum(map(v,s))
            by_mark[a]+=y
            order_pairs+=y**2-sum(v(z)**2 for z in s)
            merge+=sum(defect(v,i,j)**2 for i,j in zip(s,s[1:]))
            inside+=sum(costs(z)[0] for z in s)
    q={m:Q(2,4**m)*sum(map(v,ordered(m))) for m in range(1,N+1)}
    for a in range(N+1):
        b=N-a
        predicted=Q(0)
        for j in range(1,N+1):
            z=(h(a-j,b) if j<=a else 0)+(h(a,b-j) if j<=b else 0)
            predicted+=q[j]*Q(z,2*4**(N-j))
        assert predicted==by_mark[a]/4**N
    p=am=ai=Q(0)
    for j in range(1,N+1):
        ai+=Q(2,4**j)*sum(costs(x)[0] for x in ordered(j))
        for k in range(1,N-j+1):
            m=N-j-k
            p+=2*q[j]*q[k]*Q((2*m+1)*comb(2*m,m),4**m)
            # Shift leaf labels of second trees to keep leaf masks disjoint.
            am+=Q(4,4**(j+k))*sum(defect(v,x,y)**2 for x in ordered(j)
                                   for y in ordered(k,j))
    assert p==order_pairs/4**N and am==merge/4**N and ai==inside/4**N
    print(f'N={N}: {len(forest)} ordered trees, {count} local changes, '
          'exact conditional means, distinct-pair and both cost identities pass')


if __name__ == '__main__':
    for N in range(1,8):
        check(N)

