# Illumination from a single coordinate cube of codimension two

**Theorem.** Let $n\ge3$ and let $K\subseteq[-1,1]^n$ be an unconditional convex body containing every $e_i$. Suppose $K$ contains the coordinate cube on some $B\subset[n]$ with $|B|=n-2$, i.e. $\mathbf1_B\in K$. Then $K$ can be illuminated by at most $2^n$ directions.

This is the numerical Hadwiger–Boltyanski bound, with no permutation symmetry or assumptions on the other coordinate cubes. No general strictness or antipodal pairing is asserted here. Write $A=[n]\setminus B=\{a,b\}$. By sign symmetry and convexity, coordinates can be decreased independently in absolute value while staying in $K$.

## 1. Tests

Use response vectors $y$, so the illuminating motion is $x-ty$ for some $t>0$. At a boundary point $x$, it suffices to have $v\cdot y>0$ for every normal $v$ normalized by $h_K(v)=v\cdot x=1$: in the compact polar this gives positivity near the active set and positive slack on its complement. In particular a fixed response that works at $x$ works on a neighborhood, also directly by the definition of illumination. We need only treat extreme points since a motion into the interior at a term of any convex combination works also for the combination, after scaling the motion by the positive coefficient of that term.

Put $T=\operatorname{supp}x\cap A$, $U=\operatorname{supp}x\cap B$, $J=B\setminus U$. The case $T=\varnothing$ at an extreme point requires $U=B$, since otherwise a zero in $B$ can be varied in both directions. Set $c_i=|v_i|$, $c(I)=\sum_{i\in I}c_i$, $u=c(U)$, $t=c(J)$. The nonzero overlaps agree in sign by unconditionality. Thus
$$
 u+t\le1,\qquad c_i\le1,\qquad
 1=\sum_i c_i|x_i|\le u+\sum_{i\in T}c_i|x_i|.
 \tag{1}
$$
Call $c$ polar if it is nonnegative and $h_K(c)\le1$; in particular each vector of absolute coefficients above is polar.

We assign one response to each full sign string $(\beta,\theta)\in\{\pm1\}^B\times\{\pm1\}^A$, using those signs and positive magnitudes. Magnitudes on $B$ are always one. Unless specified, the signs match the nonzero coordinates. On $A$ use these types, with $p,q$ the two coordinates in either order:

* $D$: both magnitudes strictly above one.
* $P_p$: owner $p$ has magnitude $3$, and $q$ has $1-\delta$, $0<\delta<1$.
* $L$: both magnitudes below one, specified in each case.

For $T=A$, type $D$ always works: with $m>1$ the smaller of the two magnitudes, the normal test is bounded below by
$$
 m c(A)+u-t\ge m c(A)+2u-1>0.
$$
For $T=\{p\}$, type $P_p$ always works, with margin at least
$$
 3c_p+2u-1-(1-\delta)c_q\ge\delta.
 \tag{2}
$$
For $T=A$, failure of type $P_p$ implies for some active normal
$$
 0\ge 3c_p+(1-\delta)c_q+2u-1
 \ \ge\ c_p+1-(1+\delta)c_q+2(1-|x_q|)c_q.
 \tag{3}
$$
In particular $|x_q|\ge1-\delta/2$, and if failures occur along $\delta\downarrow0$ then $c_p\to0$, $c_q\to1$, $u\to0$ and $t\to1$. The last assertion uses the original test $3c_p+(1-\delta)c_q+u-t\le0$.

For $U=B$ and $T=\{p\}$, equal $L$ magnitudes $\lambda\in(0,1)$ give margin at least
$$
 (1-\lambda)(1-c_p)+\lambda(1-c_q).
 \tag{4}
$$
This is positive unless the projection onto $A$ is the planar diamond: indeed if $c_a=c_b=1$, the projection is contained in $|x_a|+|x_b|\le1$ and the endpoints are present.

## 2. A parity assignment

For functions $f_a,f_b:\{\pm1\}^B\to\{\pm1\}$, compare $\theta$ with $(f_a(\beta),f_b(\beta))$. Give $L$ to equality on both coordinates, $D$ to disagreement on both, and $P_p$ to disagreement only on $p$. First take both functions equal to $\prod_{j\in B}\beta_j$. Whenever $J\ne\varnothing$ we can choose either common value. Thus for $T=\{p\}$ we can request $P_p$; for $T=A$ we can either request $D$, or have the choice of $P_a,P_b$, according to the given two signs.

Suppose the $A$ projection is neither a square nor a diamond. Use $L$ magnitudes $1/3$. With $J=\varnothing$, full support is automatic, a singleton in $A$ uses $P_p$ or $L$ by (2), (4), and $T=\varnothing$ uses $L$ since $c(B)=1$. For $J\ne\varnothing$ the only remaining issue is simultaneous failure of both choices in (3). This cannot occur if $1-\delta/2>\max_{x\in K}\min(|x_a|,|x_b|)$, possible because $K$ is compact and its projection is not a square.

For later use put
$$
 D_p^*=\bigcup\{\operatorname{supp}c\cap B:
               c\text{ polar},\ c_p=1,\ c(B)=1\}.
 \tag{5}
$$
Whenever $|x_p|=1$, every coordinate on $D_p^*$ vanishes, by testing against each such $c$. If the $A$ projection is a square but at least one of $D_a^*,D_b^*$ is empty, the very same assignment works for all sufficiently small $\delta$. Indeed simultaneous failures along $\delta\downarrow0$ would, by (3) and compactness of the polar, give a witness in (5) for each of $a,b$.

## 3. Diamond projection

For a diamond projection use a different assignment. At every pair of $A$ signs $\theta$, declare $a$ the owner for equal signs and $b$ the owner for opposite signs. Each signed singleton is the owner of exactly one of the four strings. Give each slot the type $P_p$ of its owner, with one exception per $\beta$: when both $A$ signs equal $\prod_{i\in B}\beta_i$, give $L$ with magnitudes $1/3$ on $a$, $1/6$ on $b$.

With $J=\varnothing$, the exceptional slot covers $T=\varnothing$. The signed owner slot handles $T=\{p\}$, even in the exceptional case, since then $c_a+c(B)\ge1$ and $(1/3)c_a+c(B)-(1/6)c_b>0$. Full support requires no test. With $J\ne\varnothing$, any requested $\theta$ is available with its ordinary owner type, by choosing the parity. This handles singletons by (2).

Now $T=A$, $J\ne\varnothing$. If the matching $P_p$ fails, (3) and $|x_p|+|x_q|\le1$ give $|x_p|\le\delta/2$. Switch to the owner-$q$ string matching the sign on $q$ but not on $p$. For any active normal the test is at least
$$
 3c_q+2u-1-(1-\delta)c_p
 \ge c_q+1-(1-\delta+2|x_p|)c_p\ge0.
$$
If this also fails there must be equality throughout, so $c_q=0$, $c_p=1$, $|x_p|=\delta/2$, $u=1-\delta/2$, and every coordinate in $F=U\cap\operatorname{supp}c$ has absolute value one. Therefore
$$
 |x_p|=\max\{|z_p|:z\in K,\ |z_i|=1\ (i\in F)\}.
$$
Indeed $x$ realizes the value and the polar vector bounds every such $|z_p|$ by $1-c(F)$. There are finitely many such maxima over $F\subseteq B$ and $p\in A$. Choose $\delta\in(0,1)$ so that $\delta/2$ avoids them. This proves the diamond case.

## 4. Square projection with separate representatives

We have $c(A)\le1$ in addition to (1). Suppose both sets (5) are nonempty and we can choose distinct $i_p\in D_p^*$ for $p=a,b$. In §2 use $f_p(\beta)=\beta_{i_p}$. Give $D$ both magnitudes $2$, and $L$ both magnitudes $1-\eta$ with $0<\eta<1$. We will first choose $\delta$ sufficiently small, then $\eta$ sufficiently small.

For $T=A$, we claim that all sufficiently small positive $\delta,\eta$ work. Suppose not and take missed points along $\delta,\eta\to0$ with limit $x\in K$. At the limit choose $\beta$ matching the nonzero $B$ signs and making $f_p(\beta)$ disagree with the sign at each $p$ with $|x_p|=1$: its pivot $i_p$ is zero and the pivots are distinct. Choose $\theta$ matching the nonzero signs in $A$. At $\delta=\eta=0$ the assigned response has every magnitude at least one and a strict bonus on every unit coordinate in $A$.

For clarity, even if some $A$ coordinates vanish at the limit, fix $\theta$ to be the original signs along a subsequence and test only normals obtained from that sequence. At each missed point there is a failing active normal for this chosen slot. Pass to a convergent subsequence of those normals; the limiting normal is active at $x$, and both $A$ signs are still matched on the normal (possibly at zero coordinates of $x$). Giving the worst sign to the zero coordinates in $B$ yields limiting margin at least $c(A)+2u-1$, with $u$ now taken on the support of $x$ in $B$. This is nonnegative by (1), and equality would require $u=0$, $c(A)=1$ and all the mass on $A$ concentrated on unit coordinates. The strict bonuses exclude this. This contradicts failure and proves the claim.

Fix such a $\delta>0$ small enough to retain that conclusion for all sufficiently small $\eta$. For $T=\{p\}$ we can always choose $P_p$ or $L$, by matching signs on $B$ and choosing the free sign on $q$ equal to $f_q(\beta)$. If missed points exist along $\eta\to0$, they must fail with $L$. For a failing normal,
$$
 0\ge (c_p+u-c_q-t)+\eta(c_q-c_p).
 \tag{6}
$$
The first parenthesis is nonnegative since $c(A)+c(B)\le2$ and $c_p+u\ge1$. Thus $c_p\ge c_q$, and in the limit $c_p+u=1$, $c(A)=c(B)=1$, so $c_p\ge1/2$. Hence $|x_p|=1$ at the limiting point, by equality in (1). The pivot $i_p$ now vanishes. We can choose $P_p$ with matching signs at this limit, and (2) gives illumination by this fixed response on a neighborhood, a contradiction. Finally $T=\varnothing$ uses $L$: $c(B)=1$ and $c(A)\le1$.

## 5. Square projection with a common forced representative

The remaining possibility is $D_a^*=D_b^*=\{j\}$. For each sign string, use $D$ if $\theta_a\theta_b=\beta_j$, and $L$ otherwise. On $D$ use the owner convention of §3, with magnitudes $3$ on the owner and $1+\xi$ on the other coordinate. Give $L$ both magnitudes $1-\eta$.

First choose $\xi>0$ so small that every point with $T=\{p\}$ and $x_j=0$ is covered by the matching $D$ of owner $p$; this slot can be obtained by choosing the free sign on $q$ and then $\beta_j$. Indeed, if this uniform choice failed as $\xi\to0$, taking the failing normal in
$$
 0\ge(c_p+u-c_q-t)+2c_p-\xi c_q
$$
would yield in the limit $c_p=0$, $c_q=1$, $c(B)=1$ and $u=1$. Since $j\notin U$, a fixed subsequence of $U$ then gives a witness in (5) for $q$ supported on $B$ away from $j$, impossible.

For $T=A$, if $D$ can be chosen it works. Otherwise a matching $L$ is available. If misses existed for $\eta\to0$, the limiting normal for the latter choice would have $c(A)=1$, $u\to0$ in (1), forcing at least one coordinate of $A$ to have absolute value one at the limiting point. Then $x_j=0$ there. Choose $\beta_j$ for $D$, keeping the two original $A$ signs along a subsequence. As in §4 the limiting normals of failures of this chosen slot match these signs on $A$ even if a coordinate tends to zero. The $D$ test is therefore strictly positive at the limit, impossible.

With $T=\{p\}$ a matching $L$ is always available. If misses existed along $\eta\to0$, (6) would again give a limiting point with $|x_p|=1$, whence $x_j=0$. The fixed $D$ slot of owner $p$ from the first step of this section works in a neighborhood. With $T=\varnothing$ use $L$ as before. Taking $\eta$ sufficiently small finishes the proof. $\square$

## Context

[Sun and Vritsiou, Theorem 2 and Proposition 3](https://arxiv.org/pdf/2407.11331#page=3) prove the strict antipodal conclusion for non-parallelotopes having a single $(n-1)$-cube, or all $(n-2)$-cubes. Their Theorem 1 treats the unconditional three- and four-dimensional cases. Here the numerical bound uses only **one** $(n-2)$-cube; no other pair of coordinates is required to span a square. The distinction from strictness matters: products of a cube with one or two coordinate diamonds can be parallelotopes satisfying this hypothesis.
