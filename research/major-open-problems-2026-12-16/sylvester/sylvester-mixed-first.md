# A first mixed-volume simplex comparison and an affine-extrapolation inequality

These results concern **one** random factor in a mixed volume and the addition of one extrapolated point. They do not solve the ordinary Sylvester–Blaschke problem, which requires the volume of one random simplex. No claim of priority.

Let $K\subset\mathbb R^d$ be a full-dimensional convex body, $g$ its centroid, $X_1,\ldots,X_n$ independent uniform points in it, and $P_n=\operatorname{conv}\{X_1,\ldots,X_n\}$. The expectation of a random convex body denotes its Minkowski expectation, defined by averaging its support function. Mixed volumes have convention $V(K[d])=|K|$.

## The comparisons

For $d\ge1$ and $n\ge1$ one has the sharp inclusion and inequality
\[
 E P_n\subset g+\frac{d(n-1)}{dn+1}(K-g),\qquad
 \frac{E V(K[d-1],P_n)}{|K|}\le \frac{d(n-1)}{dn+1}. \tag{1}
\]
For $n\ge2$ equality in the second inequality holds exactly for simplices. The constant of the inclusion is also sharp, but equality of the support function in a single direction merely requires a pyramid in that direction, not equality of the sets.

Let $c_1,\ldots,c_n$ be arbitrary real coefficients with $\sum c_i=1$, and $B_i$ independent Beta$(1,d)$ variables. Then
\[
 E\left[\frac{|\operatorname{conv}(K,\sum_i c_i X_i)|}{|K|}-1\right]
 \le (d+1)E\left(-\sum_i c_i B_i\right)_+ . \tag{2}
\]
With both signs present equality holds exactly for simplices. Without a negative coefficient both sides vanish for every $K$.

More generally, if $C$ is any nonempty compact convex subset of the affine coefficient hyperplane $\sum c_i=1$ and $Q_X=\{\sum c_i X_i:c\in C\}$, then
\[
 E Q_X\subset g+\Lambda_C(K-g),\qquad
 \frac{E V(K[d-1],Q_X)}{|K|}\le\Lambda_C,
 \qquad \Lambda_C=E h_C\big((1-(d+1)B_i)_{i=1}^n\big).
\]
Here $h_C$ is the support function in $\mathbb R^n$; $\Lambda_C\ge0$ by Jensen. The mixed-volume bound is sharp on every simplex. The first inclusion of (1) is the special case $C$ the entire nonnegative coefficient simplex. The volume in (2) is the actual volume of the hull with $K$, not a formal replacement of $V(Q_X[d])$ by its first mixed volume.

## Proof

Fix a unit normal $u$, put $h=h_K(u)-u\cdot g>0$, and define the nonnegative, mean-one distance variable
\[
 H=\frac{h_K(u)-u\cdot X}{h}
\]
for a uniform $X\in K$. Then $H$ is dominated in convex order by $B'=(d+1)B$, with $B$ of law Beta$(1,d)$. Indeed $S(t)=\Pr(H\ge t)$ has $S^{1/d}$ concave from 1 to 0 on the support interval $[0,L]$, by Brunn–Minkowski on the nested cuts. Comparing with its chord gives $1=\int S\ge L/(d+1)$, so $L\le d+1$. The survival of $B'$ is $S_0(t)=(1-t/(d+1))_+^d$ for $t\ge0$. Since $S^{1/d}$ is concave, $S-S_0$ can only change sign from positive to negative on the support and is nonpositive afterwards. It has integral zero. Therefore $E(H-t)_+\le E(B'-t)_+$ for all real $t$, which implies the claimed convex order by piecewise affine approximation on the common compact support.

Unless the two laws agree, the stop-loss inequality is strict for every $0<t<d+1$. In fact $L<d+1$ then, giving strict negative difference near $d+1$, and concavity and equality of integrals force strict positivity for all sufficiently small positive $t$. Equality of laws is equivalent to $K$ being a pyramid with base the support face $F=K\cap\{u\cdot x=h_K(u)\}$. Indeed equality implies $S'(0+)=-d/(d+1)$; by slicing, $S'(0+)=-h|F|_{d-1}/|K|$. The section areas converge to the area of $F$ at this endpoint by compactness and convexity (interpolate $F$ toward an opposite point for the lower bound). The pyramid from $F$ to any point of maximal distance $Lh=(d+1)h$ has volume $|K|$, so by inclusion equals $K$. The converse follows by homothety of cuts. The interval case uses zero-dimensional area one.

Apply the convex order successively to the independent $H_i$. In particular
\[
 E h_{Q_X}(u)=u\cdot g+h\, E h_C((1-H_i)_{i=1}^n)
 \le u\cdot g+h\,\Lambda_C .
\]
This proves the general inclusion. For $P_n$, the scalar is $1-(d+1)E\min_i B_i=1-(d+1)/(dn+1)$. For $n\ge2$ and a nonpyramidal direction, the comparison is strict there: condition on the minimum of the other distances, almost surely in $(0,d+1)$, and use strict stop-loss for the first distance alone. Integrating with the mixed-volume formula
\[
 V(K[d-1],L)=\frac1d\int_{S^{d-1}}h_L(u)\,dS_K(u)
\]
proves the mixed-volume inequalities, with $S_K$ ordinary surface area measure. 

For (2), use the identity
\[
 |\operatorname{conv}(K,z)|-|K|=\frac1d\int (u\cdot z-h_K(u))_+\,dS_K(u)
\]
from the visible facet pyramids for polytopes, and Hausdorff approximation and weak continuity of surface area measure in general. Thus the left side of (2) is the integral of $E(-\sum c_i H_i)_+$ against the probability $h\,dS_K/(d|K|)$. The upper bound follows by the same independent convex comparisons. With mixed signs fix $c_i>0$ and condition on all other coordinates. The threshold $-\sum_{j\ne i}c_j H_j/c_i$ lies in $(0,d+1)$ with positive probability: take one negative-coefficient distance small positive and all remaining distances much smaller. The distance law has positive density throughout its support interior. Thus here too a nonpyramidal direction gives strict inequality.

In either strictness case equality requires a pyramid in $S_K$-almost every direction. Each such direction is a facet normal carrying probability exactly $1/(d+1)$ under $h\,dS_K/(d|K|)$ by the derivative computation. There are therefore exactly $d+1$ of them, and they account for all the boundary area. Their closed facets cover the boundary: otherwise a relatively open patch of convex boundary, necessarily of positive area, lies outside their union. Consequently $K$ is a bounded polytope with $d+1$ facets, hence a simplex. Conversely all simplex facet directions have the required distance law. This proves the equality statements.

## Scope and comparison literature

The expected convex hull is a standard object; see e.g. D. J. Fresen and R. A. Vitale, https://arxiv.org/abs/1402.2718, for concentration around it, and the general sublinear expectation framework https://www.sciencedirect.com/science/article/pii/S0196885821000890. The one-dimensional projection comparison is the elementary cap form of a Berwald-type inequality. Targeted searches on expected mixed volumes of random hulls, expected convex-hull inclusions and random affine extrapolation have not yet identified these precise sharp mixed-volume statements. This is not a priority certification.

For $j\ge2$ replacing the random support functions by their expectations in $E V(K[d-j],P_n[j])$ would compute a **different** integral, for independent copies of the random hull. Even on a simplex the inclusion of the expected hull need not be equality in nonfacet directions.
