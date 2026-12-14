# Counting facets by ties in binary encodings

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Let $g(n)$ denote the largest possible number of facets of a full-dimensional polytope with vertices in $\{0,1\}^n$.

**Theorem.** There are absolute constants $C,n_0$ such that for $n\ge n_0$,
$$
 g(n)\ \ge\ \frac{n!}{n^{C\log\log n}} .
$$
Thus $\log(n!)-\log g(n)=O(\log n\log\log n)$. We do not establish a polynomial gap or determine the order of $g(n)$ up to a constant factor.

**Corollary (negative answer to [Castillo and Ferroni, Conjecture 5.1](https://arxiv.org/pdf/2608.27247#page=9)).**
$$
 \lim_{n\to\infty}\frac{\log(n!)-\log g(n)}{(\log n)^2}=0,
$$
rather than the conjectured strictly positive constant. Indeed the upper bound on $g(n)$ in [1] gives $\log(n!)-\log g(n)\ge2\log n-O(1)$, and the theorem supplies the other direction. It remains open here whether this difference grows faster than $\log n$.

The problem goes back to Fukuda and Ziegler in the 1990s. Fleiner, Kaibel and Rote [1] proved $g(n)=O((n-2)!)$. The construction of Castillo and Ferroni [2, Theorem 1.1] gives $g(n)\ge (n-\lceil 2\log_2 n\rceil-1)!$ for $n\ge10$, and in particular the correct first two terms of $\log g(n)$ with an error $O((\log n)^2)$. We use their idea of encoding a strictly convex sequence on the Hamming layers of a large cube. Instead of one binary encoding per layer, we give each layer two choices. Random ties between these choices give many additional facets. The proof is existential, not an explicit construction of the same kind as [2].

A separate [companion](FACE-FLAG-COUNTS.md) gives simultaneous quantitative comparisons for faces and flags in all dimensions. An [independent extension](UNIFORM-GRID.md) treats integer grids.

## 1. A random hyperplane lemma

Write $\|t\|$ for distance to the nearest integer, and $\mathbb T=\mathbb R/\mathbb Z$. Let $X$ be a finitely supported random vector in $\mathbb Z^d$ whose law, allowed to vary with $d$, satisfies
$$
 |\mathbb E e^{2\pi i\langle t,X\rangle}|
 \le \exp\left(-c\sum_{i=1}^d\|t_i\|^2\right)
 \quad(t\in\mathbb T^d)
 \tag{1}
$$
for a fixed $c>0$.

**Lemma.** There are $\beta,\eta>0$ depending only on $c$ such that for all sufficiently large $d$, with probability at least $\eta$, $d-1$ independent copies of $X$ span a real hyperplane $H$ and its mass under the law of $X$ is at most $e^{-\beta d}$.

We use the swapping method of the random matrix literature, in particular the unsaturated-subspace argument of Maples [3, §2.3]. Here the coordinates may be dependent. We give the details to show exactly which Fourier hypothesis suffices.

**Rank and sparse normals.** Any rational subspace of codimension $h$ has mass at most $\rho^h$, where
$$
 \rho=\int_{\mathbb T}e^{-c\|t\|^2}\,dt<1 .
$$
Indeed, take $h$ integral independent linear equations defining the subspace and integrate their joint characteristic function over $\mathbb T^h$ with normalized Haar measure. Keep only the factors in (1) corresponding to $h$ independent columns of the equation matrix. The induced transformation of $\mathbb T^h$ preserves Haar measure, since an integer matrix with nonzero determinant is surjective on this torus. This gives the bound. The same statement holds for any coordinate projection, by setting unused frequencies to zero.

Consequently the probability that the $d-1$ samples are independent is at least $\prod_{h=2}^\infty(1-\rho^h)>0$, by sequential exposure. The probability that a nonzero normal to their span has at most $\delta d$ nonzero coordinates is bounded by
$$
 \sum_{1\le s\le\delta d}\binom ds\binom{d-1}{s-1}\rho^{d-s}.
$$
Indeed, on a designated support of size $s$ the projected rows must have rank at most $s-1$, so some $s-1$ of them span a proper subspace containing the rest. This sum decays exponentially in $d$ for sufficiently small fixed $\delta>0$, by $\binom ds\le(ed/s)^s$. Fix such a $\delta$.

**Comparison law.** Let $H=u^\perp$ be a rational hyperplane with an integral normal $u$ supported on at least $\delta d$ coordinates. Put
$$
 A(t)=\sum_i\|t u_i\|^2,\quad S_a=\{t\in\mathbb T:A(t)\le a\},\quad L=64,\quad a_0=\frac{\delta d}{24 L^2}.
$$
For $0\le a\le a_0$ one has
$$
 |S_{L^2a}|\ge L |S_a|,
 \tag{2}
$$
where bars denote Haar measure. In fact an $L$-fold sum of $S_a$ is contained in $S_{L^2a}$ by the triangle inequality, and the latter misses an open set since $\int A\ge\delta d/12$. For completeness, intersect $S_a$ with the grid of denominator a prime $p$. By the Cauchy–Davenport theorem the $L$-fold sum has cardinality at least the lesser of $p$ and $L|S_a\cap(p^{-1}\mathbb Z/\mathbb Z)|-(L-1)$, and is not full for large $p$. Divide by $p$ and take the limit. The sets in question are finite unions of intervals and points since $A$ is piecewise quadratic.

Take $Y$ with independent coordinates, each $0,1,-1$ with probabilities $1-\theta,\theta/2,\theta/2$, respectively, where $0<\theta\le1/4$ and $4\pi^2\theta\le c/L^2$. Its coordinate characteristic function $1-\theta(1-\cos(2\pi t))$ is nonnegative and at least $e^{-4\pi^2\theta\|t\|^2}$. Write $p_H,q_H$ for the masses of $H$ under $X,Y$. Fourier inversion at zero, (1), (2), and integration over sublevel sets give
$$
\begin{aligned}
 p_H &\le \int_{\mathbb T} e^{-c A(t)}\,dt,\\
 q_H &\ge \int_{\mathbb T}e^{-c A(t)/L^2}\,dt
 =\int_0^\infty c e^{-ca}|S_{L^2a}|\,da
 \ge L(p_H-e^{-ca_0}).
\end{aligned}
$$
Fix $\beta>0$ less than both $c\delta/(48L^2)$ and $\theta/3$. For $p_H\ge e^{-\beta d}$ we have $q_H\ge (L/2)p_H$ for large $d$.

**Swapping.** Call the hyperplanes satisfying both this lower bound on $p_H$ and the support condition on $u$ bad. Write $r=\lfloor d/4\rfloor$. Independent copies $Y_1,\ldots,Y_r$ lie in a fixed bad $H$ and are linearly independent with probability at least $\frac12 q_H^r$. To see this, condition each copy to lie in $H$. The unconditioned probability for $Y$ to lie in any codimension-$h$ subspace is at most $(1-\theta)^h$, by solving for $h$ pivot coordinates after the others are fixed. Thus the conditional failure probability at each step is at most $(1-\theta)^{d-r}/q_H$, and $r$ times this tends to zero.

Let $X_1,\ldots,X_{d-1}$ be the original samples, independent of these $Y$'s. If they span $H$ and the $Y$'s are independent in $H$, then some $d-1-r$ of the $X$'s complete the $Y$'s to a basis of $H$, and the remaining $r$ samples also lie in $H$. It follows that
$$
 \tfrac12 q_H^r\,\Pr(\operatorname{span}(X_1,\ldots,X_{d-1})=H)
 \le p_H^r
 \sum_{|I|=d-1-r}
 \Pr(\operatorname{span}((X_i)_{i\in I},Y_1,\ldots,Y_r)=H).
$$
Divide by $\frac12 q_H^r$ and sum over bad hyperplanes. For each $I$ the span has at most one value, giving an upper bound
$$
 2\binom{d-1}{r}(2/L)^r=o(1).
$$
Together with the rank and sparse-normal bounds this proves the lemma.

**Consequence.** If $M\ge d-1$ and $M e^{-\beta d}=o(1)$, there is a list $X_1,\ldots,X_M$ from the support of $X$ for which at least
$$
 (\eta/2)\binom M{d-1}
 \tag{3}
$$
distinct hyperplanes are spanned by sublists of length $d-1$. For a given sublist of independent samples the lemma applies, and conditional on a good resulting hyperplane, all remaining samples avoid it with probability at least $1-M e^{-\beta d}$. Count these sublists in expectation. Each successful sublist determines a distinct hyperplane, since it contains no sample outside that sublist.

## 2. Binary transfers

Take $D$ binary levels, each with $R=12$ control coordinates, and set $k=RD$, $d=k-1$. Write $e_{\ell,a}$ for their coordinate vectors ($0\le\ell<D$, $1\le a\le R$), and $b_{\ell,a}=2^\ell$. The subspace $b^\perp$ has a basis of $d$ transfers $t_i$:
$$
 e_{\ell,a}-e_{\ell,a+1}\quad (a<R),\qquad
 e_{\ell,1}+e_{\ell,2}-e_{\ell+1,1}\quad(\ell<D-1).
 \tag{4}
$$
Indeed, a vector perpendicular to them is constant on each level and doubles from one level to the next.

Join two transfers if they use a common level. This graph has maximum degree bounded by an absolute constant. Mark each transfer independently with probability $1/2$, and keep only the marked transfers having no marked neighbor. For each kept transfer independently toss a fair coin to decide whether to use it. Write $X_i\in\{0,1\}$ for the indicators of use, and $v=\sum_i X_i t_i$. At most one transfer uses any given level; thus $v$ has entries $0,\pm1$ and has support of size at most two on each level.

The random coefficient vector $X$ obeys (1) with an absolute $c>0$. Conditional on the kept set, the characteristic function has modulus $\prod_{i\ \text{kept}}|\cos(\pi t'_i)|$ at frequencies $t'\in\mathbb T^d$. Color the square of the graph with a constant number $B_0$ of colors by the greedy algorithm. Choose a color class capturing at least $1/B_0$ of $\sum_i\|t'_i\|^2$. Discarding the other factors can only increase the bound. In this class the events of being kept are independent, since their closed neighborhoods are disjoint, and each has probability at least an absolute $p_0>0$. Taking expectations and using $1-|\cos(\pi x)|\ge2\|x\|^2$ proves (1) with $c=2p_0/B_0$.

We also use exceptional transfers
$$
 v_i^\pm=e_{0,a(i)}\pm t_i,\qquad 1\le i\le d,
 \tag{5}
$$
choosing $a(i)$ so the new coordinate is outside the support of $t_i$. These have $b$-cost one and use at most three entries per level. For each Euclidean unit vector $u\in b^\perp$ there is such a transfer with
$$
 |u\cdot v_i^\pm|\ge ((R+1)\sqrt{k})^{-1}.
 \tag{6}
$$
In fact, let $\epsilon=\max_i|u\cdot t_i|$. Coordinates at a level differ from the first by at most $(R-1)\epsilon$, and $|2u_{\ell,1}-u_{\ell+1,1}|\le2\epsilon$. Iterating backwards from the top gives
$|u_{\ell,1}-2^{\ell-D+1}u_{D-1,1}|\le2\epsilon$.
Thus the distance of $u$ from $\mathbb Rb$ is at most $(R+1)\sqrt{k}\epsilon$ in Euclidean norm, but equals one. For the maximizing $i$ at least one of the two signs in (5) preserves this lower bound.

## 3. The polytope

Choose $D=\lceil C_0\log n\rceil$ with a sufficiently large absolute $C_0$. Set $m=n-k$ and $M=m+1-2d$. We choose $C_0$ such that $M e^{-\beta d}=o(1)$ and $2^D\ge k^3 n^2$ for large $n$. This is possible because $c,\beta$ do not depend on $D$. In particular $M\ge d-1$ for large $n$.

To $M$ of the layers $j=0,\ldots,m$ assign ordinary transfers $v_j$ using a list as in (3) and the isomorphism $X\mapsto\sum_i X_i t_i$ onto $b^\perp$. Assign to the remaining $2d$ layers all the exceptional transfers (5), one each. Define
$$
 H_j=4\cdot 2^D+k^3 j^2 .
$$
Give each layer a menu $\mathcal Y_j$ of two binary vectors $y_j^-,y_j^+\in\{0,1\}^k$ (possibly coincident) satisfying
$$
 y_j^+-y_j^-=v_j,\qquad b\cdot y_j^-=H_j .
 \tag{7}
$$
To obtain them, begin with the indicators of the negative and positive coordinates of $v_j$ respectively. The cost of the negative indicator is at most $3(2^D-1)<H_j$. At each level at least nine unused coordinates remain. Hence any integer between zero and $9(2^D-1)$ can be added to both costs by activating identical unused coordinates: use nine disjoint copies of ordinary $D$-bit binary notation. The required addition is at most $5\cdot 2^D$ and is in this range for large $D$. This proves (7).

Take
$$
 P=\operatorname{conv}\left\{(\mathbf 1_S,y): S\subseteq [m],\quad y\in\mathcal Y_{|S|}\right\}\subseteq \mathbb R^n.
$$
For each hyperplane in (3) let $U$ be its image in $b^\perp$, a $(k-2)$-space spanned by ordinary transfers on the chosen layers. Take a unit vector $u$ in $b^\perp$ perpendicular to $U$. Select one exceptional transfer $v_*$ satisfying (6) and set
$$
 w=b-\frac{u}{u\cdot v_*}.
$$
It annihilates all transfers in $U$ and also $v_*$, since $b\cdot v_*=1$. The resulting $k-1$ independent equalities are genuine **maximizing** ties because each menu has only two options. The exceptional transfer is independent of $U$, by its cost.

Put $h_j=\max\{w\cdot y:y\in\mathcal Y_j\}$. From (6), (7) and the costs of the transfers,
$$
 |h_j-H_j|\le (R+1)k+1.
$$
Therefore the sequence $h_j$ is strictly convex for large $n$, since the second differences of $H_j$ are $2k^3$.

For each permutation $\pi$ of the $m$ ordinary coordinates, set $a_{\pi(j)}=h_{j-1}-h_j$ for $1\le j\le m$. These coefficients are strictly decreasing in this order. The linear functional with coefficients $(a,w)$ is maximized over $P$ at value $h_0$: on layer $j$ use the unique first-$j$ subset of $\pi$ and any maximizing menu option, then telescope. These points span an affine space of dimension $n-1$. Indeed, taking one point per layer supplies $m$ consecutive differences with independent projections to the ordinary coordinates; the ties give another $k-1$ independent differences supported on the control coordinates. Some other point on layer one gives a strictly smaller value. Thus $P$ is full-dimensional and the maximizing face is a facet.

The facets obtained are all distinct. Their outward normals have the common normalization $b\cdot w=\|b\|_2^2$, so proportionality forces equality. The ordinary coefficients determine $\pi$ by their strict order, and $b^\perp\cap w^\perp=U$ recovers the chosen space. We have proved
$$
 g(n)\ge (\eta/2)\, m!\binom M{k-2}
 \ \ge\ (\eta/2)\frac{n!}{n^2(2k)^{k-2}}
$$
for large $n$, using $M\ge n/2$ and $m!\ge n!/n^k$. Since $k=O(\log n)$ this gives the theorem. $\square$

## Sources

1. T. Fleiner, V. Kaibel and G. Rote, [*Upper bounds on the maximal number of facets of 0/1-polytopes*](https://doi.org/10.1006/eujc.1999.0326), European Journal of Combinatorics 21 (2000), 121–130. See also the [authors’ abstract](https://page.mi.fu-berlin.de/rote/Papers/abstract/Upper%2Bbounds%2Bon%2Bthe%2Bmaximal%2Bnumber%2Bof%2Bfacets%2Bof%2B0-1-polytopes.html).
2. F. Castillo and L. Ferroni, [*Almost factorial many facets for 0/1-polytopes*](https://arxiv.org/abs/2608.27247), 2026, especially Theorem 1.1 and the hypersimplex encoding.
3. K. Maples, [*Singularity of Random Matrices over Finite Fields*](https://arxiv.org/abs/1012.2372), §2.3, for the swapping argument.
