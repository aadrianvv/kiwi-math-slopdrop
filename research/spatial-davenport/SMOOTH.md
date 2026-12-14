# Eventual simplex support for smooth, strictly convex norm balls

Research draft; not externally reviewed.

Let $C\subset\mathbb R^d$, $d\ge2$, be the closed unit ball of a norm. Assume $C$ is smooth (each boundary point has a unique supporting hyperplane) and strictly convex (its boundary contains no nontrivial line segment). Write $X_M=MC\cap\mathbb Z^d$, and
$$
S=S(C)=\max_{u_0,\ldots,u_d\in C}|\det(u_1-u_0,\ldots,u_d-u_0)|.
$$
A word is minimal zero-sum if it sums to zero but no nonempty proper subword does. Distinct occurrences may have equal values.

**Theorem.** For all sufficiently large $M$, every longest minimal zero-sum word over $X_M$ has exactly $d+1$ distinct letters. In particular
$$
\mathsf D(X_M)=\mathsf D^{(d+1)}(X_M)\sim SM^d.
$$
After division by $M$, each such support approaches the compact family of maximizing simplices in $C$. Its relative multiplicities approach the barycentric coordinates of zero in the corresponding simplex and are uniformly bounded away from zero. The result applies, for example, to every fixed $\ell_p$ ball with $1<p<\infty$.

This is a companion to [*Fixed-dimensional Davenport limits and eventual simplex support for Euclidean balls*](FIXED-DIMENSION.md). We use its asymptotic, the [weighted determinant theorem](WEIGHTED.md) (including its degenerate-limit refinement), and the fixed-list circuit argument in §§2.1–2.2 of [*Eventual three-point extremality of the planar disk Davenport constant*](../planar-disk-davenport/PROOF.md). The point here is to separate the roles of smoothness and strict convexity. No support conclusion for all norm balls, or for all radii, is asserted.

## 1. What smoothness gives

Write $F$ for the oriented augmented determinant of a maximizing ordered simplex $u_0,\ldots,u_d$. Its absolute value is $S>0$. Let $\beta_i$ be the affine barycentric function at vertex $i$, and put $\lambda_i=\beta_i(0)$. Replacing $u_i$ by $v$ gives determinant $F\beta_i(v)$. Hence $|\beta_i(v)|\le1$ on $C$. In particular, by central symmetry, $|2\lambda_i-1|=|\beta_i(-u_i)|\le1$, so $\lambda_i\ge0$.

For every $i$ the function $\beta_i$ has nonzero linear part: it is one at $u_i$ and zero on the affinely independent opposite vertices. Thus $\beta_i=1$ defines a supporting hyperplane at $u_i$, parallel to the affine span $H_i$ of the opposite facet. Suppose $\lambda_j=0$. Replacing $u_j$ by $-u_j$ then preserves absolute volume. For every $i\ne j$ the two maximizing simplices have the same vertex $u_i$. By smoothness their supporting hyperplanes there must coincide, so the two opposite-facet hyperplanes at $i$ are parallel. They also share at least one vertex because $d\ge2$, hence coincide. This puts both $u_j$ and $-u_j$ in $H_i$, forcing $0\in H_i$ and $\lambda_i=0$. This is impossible for all $i$ since $\sum\lambda_i=1$.

Consequently $\lambda_i>0$ for every maximizing simplex and every $i$. The maximizing ordered tuples form a compact subset of $C^{d+1}$, and their barycentric coordinates are continuous by the cofactor formula with denominator of magnitude $S$. There is therefore a common lower bound $\lambda_i\ge c>0$. The same coordinates are at least $c/2$ on all sufficiently near-maximizers by compactness.

Strict convexity was not used here. It adds that for fixed opposite vertices the face $\{v\in C:\beta_i(v)=1\}$ is the singleton $\{u_i\}$: any distinct pair would put their entire segment on a supporting hyperplane, hence on the boundary. In fact if another maximizing simplex differs only at $i$, its replacement vertex must have $\beta_i=1$, not $-1$: the determinant after replacing that position by zero stays fixed, and the barycentric coordinate of zero at that position must be positive for both simplices. Thus a maximizing simplex cannot have a distinct one-vertex replacement.

## 2. Excluding nonspanning and diffuse limits

Let longest words have lengths $N=(S+o(1))M^d$. Pass to any converging subsequence of their scaled empirical measures. If the limit spans a proper $k$-dimensional subspace $E$, apply (2) of the weighted determinant theorem to $C\times\{1\}$ with weights $M$. The product bound is strictly below $S$. Otherwise equality in the determinant factorization would give a maximizing simplex with $k+1$ vertices in $E$ forming an affine basis there and the other $d-k$ vertices projecting to an independent set in $E^\perp$. The barycentric coordinates of zero on those other vertices would vanish, contradicting §1.

The diffuse case of §2 of the weighted theorem is also impossible. It would give
$$
\limsup N/M^d\le\max_{v_1,\ldots,v_d\in C}|\det(v_1,\ldots,v_d)|<S.
$$
The strict inequality holds since equality would give a maximizing simplex with zero as a vertex. Thus, ranking distinct actual letters by multiplicity and taking limits along a diagonal subsequence, the positive limiting frequencies sum to one. Their scaled limit locations span the space.

## 3. Saturation and identifying the frequent letters

Here are the details needed to use the fixed-list circuit argument with $C$ instead of the Euclidean ball. Every primitive positive circuit on letters of $X_M$ has length at most $SM^d$ for large $M$: proper ranks give $O_C(M^{d-1})$ by minors, and in full rank the length is the absolute augmented determinant divided by the gcd of the maximal minors. Fix a finite list $I$ of positive-frequency ranks whose limit locations positively span; it exists by compactness and zero mean as in the disk argument. We may enlarge it by any fixed positive-frequency ranks.

For clarity, the following consequences use only the fixed-list quotient and the preceding circuit bound. Given $\eta>0$, enlarge to a fixed finite list on which a positive real relation $q$ of length at least $(S-\eta)M^d$ has count margins $\gg N$ and $q_i\ge m_i/2$ on $I$, where $m_i$ are the available multiplicities. This follows by shrinking and truncating counts, correcting the sum on $d$ independent limiting anchors. By §§2.1–2.2 of the disk proof, on further extraction the quotient by persistent integer relations has a fixed free matrix $B$ of rank $d+1$. The images of actual integral relations form $\mathbb Zg_M$ with $\|g_M\|\asymp N$. Positive circuits have images $k(c)g_M$ for positive integers $k(c)$, and $Bq=\tau_Mg_M$ with $\limsup\tau_M\le1$, by integral-fiber rounding. Those quotient statements require only bounded scaled columns, full rank and positive count margins.

Choose $\kappa>0$ small enough using only $I$ that $\kappa SM^d\le m_i/2$ for all $i\in I$. For every primitive positive circuit $c$ on $I$, decomposing the real nonnegative relation $q-\kappa c$ into positive circuits gives
$$
\tau_M\ge 1-\eta/S+\kappa\left(k(c)-\frac{|c|_1}{SM^d}\right).
$$
Hence every such circuit has length $(S+o(1))M^d$ by taking $\eta$ arbitrarily small, and on a common extracted quotient for $\eta<\kappa S/2$ they all have image exactly $g_M$.

Choose one such circuit, passing to fixed support. It has $d+1$ letters, gcd of maximal minors one, and a limiting maximizing simplex. Its multiplicity vector divided by $M^d$ tends to $S$ times the vector of barycentric coordinates of zero, by the cofactor formula. If another positive-frequency rank existed, add it to $I$. Express the negative of that letter by a nonnegative combination of at most $d$ of the simplex letters, possible by positive spanning. The resulting minimal positive circuit containing that letter must again have full size and a maximizing limit. It replaces exactly one anchor. By §1 the new limiting vertex equals the old one; the two limiting coefficient vectors therefore agree after identifying the replaced positions. Taking the common quotient above, subtract the two equal circuit images, divide by $M^d$ and take limits. Since the replaced coefficient has strictly positive limit, the corresponding columns of $B$ are identical. This makes the two actual letters equal for large $M$, impossible.

There are exactly $d+1$ positive frequencies. Their sum and zero barycenter identify them as the barycentric coordinates of zero in the limiting simplex. Denote the actual anchor matrix by $A$, its primitive positive circuit by $c$, the vector of actual anchor counts by $m$, and the remaining $o(N)$ letters by $w_j$. Then $m=c+o(N)$ and every $c_i\gg N$.

## 4. Rare letters by barycentric coordinates

The minor gcd gives $A\mathbb Z^{d+1}=\mathbb Z^d$. Choose integral lifts $Az_j=-w_j$, adjusting by multiples of $c$ so that
$$
z_j=\alpha_j c+e_j,\qquad -1/2\le\alpha_j<1/2,\qquad e_j\perp c,\qquad \|e_j\|=O(1).
$$
The last estimate holds by full rank of the scaled limiting anchor matrix. As in §3 of the disk argument, every subset sum of phases is uniformly $o(1)$ from an integer: a fractional part bounded inside $(0,1)$ would give, after adjusting the summed lift by a multiple of $c$, counts strictly between zero and $m$ canceling that subset. This uses $\sum\|e_j\|=o(N)$. Consequently $\sum|\alpha_j|=o(1)$ by adding the phases of each sign separately and ruling out crossing any fixed small threshold in vanishing steps. Therefore
$$
m=c+\sum_j z_j
$$
by the primitive kernel relation, and every lift has a negative coordinate since a nonnegative lift of size $o(N)$ would already give a proper zero subword.

Suppose some tail lift $z$ has sum $l=\sum_i z_i\ge-1$. Use the barycentric functions $\beta_i^M$ of the actual scaled anchors and $\lambda_i^M=\beta_i^M(0)$. For the corresponding $w$ we have exactly
$$
\beta_i^M(w/M)=-z_i+(1+l)\lambda_i^M,
\qquad |\beta_i^M(w/M)|\le \frac{SM^d}{|c|_1}=1+o(1).
$$
The first identity uses $Az=-w$ and the correction making the coefficients sum to one; the second is the determinant bound for a one-vertex replacement. Since some $z_i\le-1$ and $\lambda_i^M$ is bounded below, the integer $l$ must equal $-1$ for large $M$. Thus $\beta_i^M(w/M)=-z_i$ are bounded integers, and some one equals one. Pass to a constant lift and a limit of $w/M$. By the singleton supporting face of §1 at the limiting simplex, this limit is the corresponding vertex. The limiting barycentric coordinates must then be the unit vector there, so $z$ is the negative of that unit vector. This makes $w$ an actual anchor, a contradiction.

Every tail lift therefore has coordinate sum at most $-2$. If there are $s$ tails then $N\le |c|_1-s$. The primitive circuit itself gives a minimal word on the same permitted letters, so maximality forces $s=0$. The subsequence argument proves all stated eventual assertions. $\square$
