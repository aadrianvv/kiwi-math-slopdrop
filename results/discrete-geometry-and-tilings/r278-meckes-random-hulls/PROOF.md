# The ordinary-hull clause of Meckes's symmetric-container conjecture is false

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r278.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

Let $K=-K\subset\mathbb R^d$ be a convex body, let $X_1,\ldots,X_{d+1}$ be independent uniform points of $K$, and put
$$
 U_K=\frac{|\operatorname{conv}(X_1,\ldots,X_{d+1})|}{|K|}.
$$
[Meckes, *Volumes of symmetric random polytopes*, p. 2](https://arxiv.org/pdf/math/0305410v1#page=2) conjectures, in particular, that the moments of this ordinary random simplex over symmetric containers are maximized “when $K$ is a parallelotope or crosspolytope.” In his notation this is $U_{K,N}$ with $N=d+1$. It is not the separate question about the symmetric hull $V_{K,N}$, which includes the negative of every sample point. A [companion paper, p. 2](https://arxiv.org/pdf/math/0305411v1#page=2) also mentions “or bodies built from these” without specifying the operations in that sentence. We give a precise additional exclusion for Hanner polytopes, i.e. iterated products and free sums of symmetric intervals.

Let $S$ be a simplex with centroid zero, and let $T=\operatorname{conv}(S\cup(-S))$.

**Theorem.**
* For $d=4$ and every real $p\ge640$, $\mathbb E U_T^p$ exceeds the corresponding moment of every parallelotope and every crosspolytope.
* In every $d\ge5$, for all sufficiently large real $p$, $\mathbb E U_T^p$ exceeds the corresponding moment of every Hanner polytope. A sufficient threshold is given below.

Thus neither of the two proposed types works even in dimension four. We do not claim that $T$ itself maximizes any specified finite moment, or give a counterexample for the symmetric-hull clause.

In the plane [Meckes, Theorem 2.9](https://arxiv.org/pdf/math/0305411v1#page=4) proves both maximizing inequalities for every $p\ge1$ and strictness for polygons other than parallelograms. The [companion theorem](HIGH-MOMENTS.md) here establishes the high-moment conclusion for the symmetric hull in every dimension, with equality characterized.

## 1. The largest inscribed simplex in a symmetric container

We recall the geometry behind the minimum symmetric hull of a simplex; for the classical centering fact and volume value see [Artstein-Avidan, Einhorn, Florentin and Ostrover, pp. 3–5](https://arxiv.org/pdf/1408.2135#page=3) and the Fáry–Rédei references there. The following direct proof also gives the equality restrictions we need, including when the center is not assumed to be interior to the simplex.

Set $m=d+1$ and $B=\binom{d}{\lfloor d/2\rfloor}$. For an arbitrary nondegenerate simplex $P=[w_1,\ldots,w_m]$ write $\lambda$ for the barycentric coordinates of zero, so $\sum_i\lambda_i=1$ and $\sum_i\lambda_i w_i=0$. Then
$$
 \frac{|\operatorname{conv}(P\cup(-P))|}{|P|}
 =\frac12\sum_{\sigma\in\{-1,1\}^m}|\sigma\cdot\lambda|\ \ge B. \tag{1}
$$

Indeed for the matrix $W$ with columns $w_i$, the symmetric hull is the image of the unit $\ell_1$ ball in $\mathbb R^m$. Project the ball orthogonally along $\lambda$. Each facet has $d$-area $\sqrt m/d!$ and unit normal $\sigma/\sqrt m$. The projection volume is half the sum of projected facet areas, since almost every interior fiber has two boundary endpoints and facets parallel to the projection direction contribute zero. The remaining map $W$ on $\lambda^\perp$ has Jacobian $\sqrt{\det(WW^\top)}=d!|P|\,\|\lambda\|_2$, by Cauchy–Binet since the signed maximal minors are the barycentric coefficients times $\pm d!|P|$ with a common sign. This proves the identity.

The sum of absolute values is symmetric and convex, hence minimal at $\lambda_i=1/m$ by permutation averaging. At that vector its value including the factor $1/2$ equals
$$
 \sum_{r>m/2}\binom mr\frac{2r-m}{m}
 =\sum_{r>m/2}\left[\binom{m-1}{r-1}-\binom{m-1}r\right]=B.
$$

Write $L(K)=\max_{P\subset K}|P|/|K|$ over simplices. If $K=-K$, (1) yields $L(K)\le1/B$, and equality holds at $T$. Equality for any $K$ requires $K=\operatorname{conv}(P\cup(-P))$ for a maximizing $P$ and equality in (1), by containment and equality of volumes. In dimension $d\ge4$, this has the following consequences.

* If $m$ is even, every balanced sign vector has zero dot product with $\lambda$: at the permutation average its absolute-value term vanishes, so equality requires it to vanish for every permutation. Exchanging signs gives $\lambda_i=1/m$ for every $i$.
* If $m=2k+1$ is odd, every $k$-coordinate sum is at most $1/2$, by the same equality test with $k$ negative signs and positive mean sign. In decreasing order the first $k$ sum to at most $1/2$, so the next $k$ entries are each at most $1/(2k)$. The last entry is therefore nonnegative; if zero, all first $2k$ entries must equal $1/(2k)$. Hence at most one entry vanishes. Since $k\ge2$ and all entries are nonnegative with sum one, the largest is strictly less than $1/2$.

In either case the unique linear dependence up to scale among the $w_i$ has support at least $d$, and each $\lambda_i<1/2$. All $2m$ signed points are vertices. In fact, expressing $w_i$ as a convex combination of the other signed points, even allowing $-w_i$, would express it through the other $w_j$ with sum of absolute coefficients at most one. This is impossible if $\lambda_i=0$, and otherwise the only representation has absolute coefficient sum $(1-\lambda_i)/\lambda_i>1$.

## 2. The Hanner restriction

For $d\ge4$, a Hanner polytope with $2(d+1)$ vertices must be a free sum of a three-dimensional cube with a $(d-3)$-dimensional crosspolytope, up to linear equivalence. Indeed any $r$-dimensional symmetric polytope has at least $2r$ vertices, with equality only for a crosspolytope since the generating pairs must span. Vertex counts add under a free sum and multiply under a product. A product in dimensions $r,s>0$ with $2(r+s+1)$ vertices needs $4rs\le2(r+s+1)$, or $(2r-1)(2s-1)\le3$, forcing $r+s\le3$. In a free sum the excess of two vertices must all occur in one factor; continue in that factor. In dimensions one and two, Hanner polytopes have zero excess, and in dimension three the only Hanner polytope of excess two is the cube. This proves the description.

A cube has four generating pairs with representatives in a three-dimensional space, so the body just described has a dependence on at most four generating pairs. When $d\ge5$ this contradicts the necessary condition in §1. Consequently
$$
 L(H)<1/B\qquad\text{for every Hanner polytope }H,\quad d\ge5. \tag{2}
$$
There are finitely many Hanner types in fixed dimension, and $\|U_K\|_p\to L(K)$ by continuity of simplex volume and full support of the samples. This already implies the second assertion of the theorem.

## 3. Finite exponents

For all $0<\epsilon<1/4$ we have
$$
 \mathbb E U_T^p\ge\epsilon^{dm}
 \left(\frac{(1-4\epsilon)^m}{B}\right)^p .\tag{3}
$$
Indeed require sample $i$ to lie in $(1-\epsilon)w_i+\epsilon T$, where $w_i$ are now the vertices of the centered $S$. This event has probability $\epsilon^{dm}$. In $S$-barycentric coordinates the vertices of $T$ are $e_j$ and $(2/m)\mathbf1-e_j$, of $\ell_1$ norm at most three. The matrix of sampled barycentric columns is $I+E$ with induced $\ell_1$-operator norm of $E$ at most $4\epsilon$. The absolute determinant, which is the sampled volume divided by $|S|$, is therefore at least $(1-4\epsilon)^m$ by the eigenvalue bound.

In dimension four, every simplex in the crosspolytope or cube has volume fraction at most $1/8$. It suffices to use vertices by separate convexity. In the crosspolytope a full-dimensional choice must use all four axes, with one opposite pair, giving fraction $2/2^4$. For $[-1,1]^4$, the determinant with rows $(1,x_i)$ at five cube vertices is divisible by $16$ after subtracting one row from all others. Its absolute value is at most $5^{5/2}<64$ by Hadamard, hence at most $48$, giving fraction $48/(4!\,16)=1/8$. Here $B=6$. Take $\epsilon=1/256$ in (3). Then
$$
 \frac{\mathbb E U_T^p}{(1/8)^p}\ \ge\
 2^{-160}\left[\tfrac43(63/64)^5\right]^p
 >2^{-160}(6/5)^p\ \ge 1\qquad(p\ge640),
$$
using $(63/64)^5\ge1-5/64$ and $(6/5)^4>2$.

For completeness, in dimensions $d\ge5$ put $\delta=(2^d d!)^{-1}$. A Hanner polytope has a representative with integral vertices in $[-1,1]^d$, by its recursive construction. Thus $L(H)=a/v$ with $a,v$ integers, $v=d!|H|\le1/\delta$, using a triangulation and a maximum simplex on vertices. By (2), $Ba\le v-1$, so $L(H)\le(1-\delta)/B$. Taking $\epsilon=\delta/(8m)$ in (3) gives $(1-4\epsilon)^m\ge1-\delta/2$. The ratio of this last bound to $1-\delta$ is at least $1+\delta/2$. Since $\log(1+\delta/2)>\delta/4$, a sufficient threshold is
$$
 p\ \ge\ \frac{4dm}{\delta}\log\!\left(\frac{8m}{\delta}\right).
$$
No optimization of this threshold is intended. $\square$
