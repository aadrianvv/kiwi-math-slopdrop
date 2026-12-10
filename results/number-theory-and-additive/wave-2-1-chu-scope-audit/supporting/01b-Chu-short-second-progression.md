# Chu's sum-dominance conjecture: the entire short quotient branch

**Claim.** Normalize the two progressions as X={0,...,n−1},
Y={x+ip/q: 0≤i≤m}, with p>q≥2 coprime and 0<x<n−1. If
m<q, their union is not sum-dominant. If x is noninteger this
removes a whole range of the only denominator branch left in the
companion note. The same proof in fact handles *all* m when n≤p.
More generally, it handles any configuration with
(X−X)∩(Y−Y)⊂Y−X, or with that intersection equal to {0}.

## Exact identity, with overlaps retained

Write U=X−X, V=Y−Y, C=Y−X, t=2x+mp/q−(n−1), B=U\C.
Central symmetry of C gives −C=C−t, and the sumset shifted by −(n−1)
is U∪C∪(V+t). The difference set is U∪C∪V∪(−C).
Starting both counts at the common base U∪C, and translating the
sumset's contribution from V+t by −t, gives

  |A−A|−|A+A|
     = |(−C)∖(U∪V∪C)| − |V∩B| + |V∩(B−t)|.   (1)

Indeed the additional contribution from V on the difference side is
|V|−|V∩(U∪C)|; the additional contribution from V+t on the sum side
is |V|−|V∩((U−t)∪(−C))|. Expand these two unions using the disjoint
pieces C and B, and −C and B−t. The terms |V∩C| and |V∩(−C)| cancel by
symmetry of V. Formula (1) is exact even when the mixed and internal
sets overlap. In particular it settles the problem if V∩B=∅.

## Proof if U∩V={0}

If U∩V={0}, the only possible loss in (1) is one, from 0. If
0∈C there is no loss. Also t=0 gives equal cardinalities. Otherwise
assume 0∉C, i.e. X and Y are disjoint. Since 0<x<n−1 and x∉X,
x is then noninteger. Let e=x+mp/q, the last point of Y.

* If t>0 then e>n−1−x, so max C=e is strictly above max(−C).
  Also e>mp/q so e∉V. If e were in U it would be an integer with
  0<e≤n−1, which would put e in X∩Y. Thus e lies outside U,V,−C.
* If t<0 then x−(n−1)<−e, so min C=x−(n−1) is strictly below
  min(−C). It is noninteger and hence outside U. Because
  x+e<n−1 and x>0, we have e<n−1, so x−(n−1)<x−e=−mp/q.
  Hence it is outside V too.

Negating the indicated point gives an element of
(−C)∖(U∪V∪C), as U,V are symmetric. This pays for the maximum
loss of one in (1).

The integer members of V are precisely the multiples kp with
|k|≤floor(m/q). Those in U must also satisfy |kp|≤n−1. Therefore
U∩V={0} if m<q or n≤p, proving both claimed ranges.

## What remains

In the previously isolated divisor branch (x noninteger in (1/q)Z),
this leaves only m≥q and n≥p+1, and only instances having a nonzero
uncovered contribution from V∩(U\C) in (1). There is no claim this
is the full conjecture or a priority claim. See
[Chu (2019)](https://arxiv.org/abs/1903.03533) and
[Kumar–Mohan–Pandey (2026), Theorem 2](https://math.colgate.edu/~integers/aa58/aa58.pdf).
