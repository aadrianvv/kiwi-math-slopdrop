# Arithmetic closure for simple Gale rank two in dimension at least 50

**Theorem.** Let $P=-P$ be a $d$-polytope with $d\ge50$ and $n=d+2$ antipodal vertex pairs. If the rank-two linear Gale columns are nonzero and pairwise nonparallel then $s(P)\ge3^d$. Equivalently, this covers the polar cube sections under the stated hypotheses. It is not a statement that all sections with repeated directions in large ambient dimension follow: the separate compression argument can give small residual dimensions.

Use the link restriction lemma and the Walsh-channel estimate with the same notation. Set
\[
 c_i(n)=2^{-i-1}
       \sum_{\substack{s<i\\i-s\ {\rm odd}}}(i-s+1)\binom ns,\qquad
 m=\lfloor(d-1)/2\rfloor.
\]
For each $i$ from 2 to $m$ the palindromic excess $\Delta_i=\Delta_{d-i}$ contributes at least
\[
 (2^{d-i}+2^i)\Delta_i\ge
       \frac{c_i(n)}{i+1}\sum_F e_F g_i(F).
\]
The pair of degrees $1,d-1$ separately contributes at least $4\cdot 2^{d-1}=2^{n-1}$. Our task is to pay $\sum_F\sum_{i=1}^m 2^i g_i(F)$.

## 1. Two numerical inequalities

For $n\ge52$ and $j\le\lfloor(n-3)/2\rfloor$ one has
\[
 \begin{array}{ll}
 \displaystyle\sum_{i=3}^j c_i(n)\ge j\,2^{j+1}-16
              =\sum_{i=3}^j (i+1)2^i & (j\ge3),\\[1mm]
 \displaystyle\sum_{i=2}^j\frac{2c_i(n)}{i+1}\ge 2^{j+1}-2 & (j\ge2).
 \end{array}                                                   \tag{1}
\]
By monotonicity it suffices to test $n=\max(52,2j+3)$. For $j\ge100$ put $k=\lfloor(n+1)/3\rfloor$, one of the modes of $\binom nk2^{-k}$. Then $3\le k+1\le j$ and
\[
 c_{k+1}(n)\ge \tfrac12\binom nk2^{-k}
             \ge\frac{(3/2)^n}{2(n+1)}\ge j\,2^{j+1}.
\]
The last ratio is $\frac{27}{64j(j+2)}(9/8)^j$, greater than one at $j=100$ and increasing thereafter. This single term suffices for both inequalities. Here is an exact replay for the finite initial part.

```python
from math import comb
from fractions import Fraction as F
a,b=[],[]
for j in range(2,100):
 n=max(52,2*j+3)
 def c(i):
  return F(sum((i-s+1)*comb(n,s) for s in range(i-1,-1,-2)),2**(i+1))
 b.append((sum(2*c(i)/(i+1) for i in range(2,j+1))/(2**(j+1)-2),j))
 if j>=3:a.append((sum(c(i) for i in range(3,j+1))/(j*2**(j+1)-16),j))
assert min(a)==(F(2101095378999511,2010535528759296),25)
assert min(b)==(F(13,9),2)
```

## 2. Facets with no missing sign

For each such $F$, the ring $D_F$ is a quotient of the ring in two variables. Thus $a_i=g_i(F)/(i+1)$ is nonincreasing through $m$: in the corresponding monomial initial ideal the surviving degree-$i$ monomials form a downset across degrees. A degree-$i+1$ uniformly chosen binary monomial becomes uniform in degree $i$ on deleting one factor chosen uniformly with multiplicity, as is checked by summing the two possible preimages. Survival implies survival after deletion. By summation by parts with the first inequality of (1),
\[
        \sum_{i=3}^m c_i(n)a_i
                       \ge \sum_{i=3}^m 2^i g_i(F).
\]
The two initial costs are at most $2\cdot2+4\cdot3=16$ per such facet. Their number $N_0$ is at most $2^n/(n+1)$: two distinct sign vertices in $\ker A$ differ on at least three indices, so their radius-one Hamming balls are disjoint.

## 3. Facets with one missing sign

Here $D_F$ is a quotient of a one-variable polynomial ring with dimension one in degree 1, so its $g_i$ are 1 through some $j\ge1$ and 0 thereafter up to $m$. For $j\ge2$ the second inequality in (1) pays the entire cost since $e_F=2$.

If $j=1$, then $g_2(F)=0$, so there must be a missing edge among its vertices: otherwise no boundary nonface could kill the degree-two power of the remaining variable after the linear relations were imposed. For a missing index $t$ the unique affine dependence on the $n-1$ vertices of $F$ has coefficients proportional to $\epsilon_j\det(a_t,a_j)$ for $j\ne t$. These are nonzero by hypothesis. If two vertices form a missing edge, then all the coefficients on the **other** vertices have the same sign. Indeed otherwise there exist strictly positive values on these other vertices, and zero on the two, orthogonal to the affine dependence. These values are evaluations of an affine function on $F$, since its space of affine dependencies has dimension one, and so they expose exactly that edge, a contradiction. Therefore at most $2n\binom{n-1}{2}$ such facets occur, by choosing $t$, the edge, and the common sign (the two omitted coefficients necessarily have the opposite sign: a lone coefficient of a sign would express that vertex as a convex combination of the others).

Consequently the total remaining cost is at most
\[
       16\,2^n/(n+1) +4n\binom{n-1}{2}<2^{n-1}\qquad(n\ge52)
\]
by direct comparison at 52 and monotonicity after dividing by $2^n$. This is covered by the degree-one pair. All unused contributions are nonnegative. The link restriction lemma now proves the theorem.
