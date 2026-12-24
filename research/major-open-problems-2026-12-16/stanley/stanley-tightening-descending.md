# Descending-top nonrepresentable families for anchored interval tightening

Private exact addendum, 17 December 2026, to the [interval tightening theorem](stanley-interval-tightening.md). The 13- and 14-point fixtures there are small checks. This family shows the construction is not implied by the generic observation that if \(h_r-k\ge h_{r-1}\), one may retain one top extension per degree-\((r-1)\) monomial and delete \(k\) other tops from any known pure realization.

Fix \(K\ge5\), let \(t=K+1\), and take \(N\) to be the rank-\(K\) truncation of the direct sum of \(t\) disjoint \(m\)-point uniform rank-two blocks (\(m\ge3\)) and the singleton \(e\). Order the blocks consecutively after \(e\). This is simple laminar. Its rank-\(K\) bases have only the proper quota cap 2 on the named blocks.

Choose \(K-5\) common-anchor points in different reserved blocks, and keep six other blocks for eight target points in disjoint pairs \(A,B,C,D\). Place one point of \(A\) in each of the first two of these six blocks, one point of \(B\) in each of the next two, and one point of each of \(C,D\) in each of the last two. Let \(Z\) consist of \(e\) and the reserved points. Tighten the five bases \(Z\cup X\cup Y\) for the pairs \(XY\in\{AB,AC,AD,BC,BD\}\). They have at most one point per nonsingleton block and are free (any one-element exchange respects the cap 2). Their intersections have at most \(K-2\) points, and they share \(e\). Thus the interval tightening theorem applies to \(M'=(N')^*\). The matroid \(N'/Z\) restricted to the eight target points has precisely the five named nonbases among its four-subsets, since at most two target points occupy any one block. It is Vámos (Ingleton \(15<16\)); \(M'\) is nonrepresentable.

The largest hyperplane of \(N\) has \(m\lfloor(K-1)/2\rfloor+((K-1)\bmod 2)\) points: use that many whole blocks of cost 2 in rank and fill the odd remainder with \(e\), if necessary. Any rank-\((K-1)\) set has total occupied-block cost \(K-1\), so no larger is possible for \(m\ge3\). These extreme hyperplanes survive tightening: a rank-\(K\) extension of their selected bases can use two points from at least one block, hence is not a removed basis. No larger new hyperplane is created, since a set of size \(>K\) containing a removed free basis also contains a retained neighbor of it. Hence \(M'\) has girth \(n-m\lfloor(K-1)/2\rfloor-((K-1)\bmod2)\), for \(n=tm+1,\ r(M')=n-K\). This gives unbounded shortfall below paving as \(m\to\infty\); the cogirth is 3 from any block triple of \(N'\). The independent rank-two flats of \(M'\) have size 2 since this girth is greater than 3.

## Exact top difference

Put \(k=K-1,\ c=m-1\) and let
\[
 P(z,u)=(1+zu)(1+mzu+((1+z)^m-1-mz)u^2)^t.
\]
Its coefficient of \(z^j u^l\) counts subsets \(J\subseteq E\) with size \(j\) and pre-truncation sum-rank \(l\). In \(M=N^*\), the complement \(E\setminus J\) is independent iff that sum-rank is at least \(K\). Its ordinary h-polynomial contribution is \(x^{n-j}(1-x)^{j-K}\). The last first difference from this contribution is \((j-K+1)(-1)^{j-K}\). Summing this sign-weighted value over all subsets without rank restriction gives 0 by binomial identities, so the actual last difference is
\[
 \Delta=h_r(M)-h_{r-1}(M)
 =(-1)^{K+1}\sum_{l=0}^{k}[u^l]\,(z\partial_z-k)P(z,u)\big|_{z=-1}.
\]
At \(z=-1\) the block factor is \((1-u)(1-cu)\), with derivative \(z\partial_z=-m u(1-u)\); the singleton factor and derivative are \(1-u,-u\). The formula thus simplifies to
\[
 \Delta=(-1)^k[u^k]\left[-u(1-u)^{t-1}(1-cu)^t-t(c+1)u(1-u)^t(1-cu)^{t-1}-k(1-u)^t(1-cu)^t\right].
\]
As a polynomial in \(c\), its degree-\(k\) coefficient is \(t\binom{t-1}{k-1}-k\binom tk=0\). The degree-\((k-1)\) coefficient is
\[
 \binom{t}{k-1}+t\binom{t-1}{k-1}+t^2\binom{t-1}{k-2}-kt\binom{t}{k-1}
 =(2-k)\binom{t}{k-1}<0 .
\]
Consequently for every \(K\ge5\), all sufficiently large \(m\) give \(h_r(M)<h_{r-1}(M)\), and the tightened dual has last difference \(\Delta-5\). This is a nonrepresentable, non-paving and non-dual-paving family with **unbounded rank and corank** and descending tops. No increasing-first-difference argument applies.

For the smallest explicit fixture, \(K=5,t=6,m=3\), the pre-tightening h-vector is
\[
 (1,5,15,35,70,126,210,330,495,715,1001,1365,1820,2365,2355);
\]
the last entry becomes \(2350\). The last difference can be checked without the full vector: the first five coefficients of \(P(-1,u)\) are \(1,-19,165,-867,3075\); those of \(z\partial_zP|_{z=-1}\) are \(0,-19,324,-2505,11610\); subtract 4 times the first list and sum to get \(-10\). For this fixed \(K=5\) and any \(m\ge3\), the formula is \(-10-685(m-3)-750\binom{m-3}{2}-240\binom{m-3}{3}\) (evaluate the degree-3 formula at \(m=3,4,5,6\)).

**Scope comparison.** A block missed by any one removed basis and that new circuit-hyperplane are disjoint proper cyclic flats of \(N'\). Their complements rule out strict half-weight in \(M'\); descending \(\Delta\) also excludes any first-difference-only criterion, including the earlier weak-positive and high-cogirth paths. As \(n<2r\) and cogirth is 3, the [Davis small-flat and restriction conditions](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/cogirth/) fail (\(2r(n-c-r+1)=2r(K-2)>n\), and no subset can be larger than \(2r\)). Her [weighted flat threshold](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/half/) needs \(|F|>r(a-1)\) at rank \(a\ge2\), impossible for \(a\ge3\) since \(n<2r\), and for \(a=2\) since such flats have size 2. For the older and refined [flat/laminar-contraction](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/laminar/) conditions, the extreme possible restriction cogirth is at most \(n\), far below their quantitative bound \(4(r-1)^4 T_{r-1}\). No claim to a full priority certificate for arbitrary other specialized classes.
