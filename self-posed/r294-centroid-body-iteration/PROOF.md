# Global convergence of the centroid-body iteration

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r294.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

## 1. Statement

We consider the dynamics of the ordinary centroid-body operator, defined up to a positive factor by $h_{\Gamma K}(u)=|K|^{-1}\int_K |u\cdot x|\,dx$. This is a self-posed convergence problem, not a claim about iterating the intersection-body operator.

**Theorem.** For every full-dimensional convex body $K\subset\mathbb R^n$, $n\ge2$,
$$
\lim_{j\to\infty}d_{\mathrm{BM}}(\Gamma^j K,B_2^n)=1
$$
in the multiplicative convention. In fact normalizing every iterate to covariance $I/(n+2)$ gives convergence in Hausdorff distance to $B_2^n$.

A classification of fixed points up to dilation has been posted by [S. Chen](https://hexagonmath.org/2611.00335v1). The fixed-point classification is prior work. For fixed bodies see in particular [Chen, Theorem 4.1](https://hexagonmath.org/pdf/2611.00335v1#page=8) for the affine eigenfunctions and rotational quadratic orthogonality, [§§6–8](https://hexagonmath.org/pdf/2611.00335v1#page=12) for scalar regression and symmetry, and [§12](https://hexagonmath.org/pdf/2611.00335v1#page=20) for the independent sphere-transitive subspace criterion. Our subsequent dynamical estimates are different. A fixed-point classification alone does not address recurrence, and we do not invoke one here. Our proof gives a strict determinant contraction on affine orbits of bodies with small stabilizer, and uses the squared-half-chord convergence theorem of the companion [*Iterating the centroid body with a single reflection*](REFLECTION.md) for the complementary case.

After one iteration the body is origin symmetric. From here on use the probability
$$
d\nu_K(x)=\frac{x\cdot n_x}{n|K|}\,dS(x),\qquad x\in\partial K,
$$
the cone measure, where $n_x$ is the outward unit normal. Equivalently a uniform point in $K$ has the form $RX$ with $X\sim\nu_K$ and $R$ independent with density $nr^{n-1}$ on $(0,1)$. Write
$$
h(u)=h_L(u)=\int |u\cdot x|\,d\nu_K(x),\qquad L=\Gamma K.
$$
This agrees up to a scalar with the usual integral over $K$; scalar normalizations are immaterial and this one has $\Gamma(TK)=T\Gamma K$ for invertible $T$. By (1) of the companion a single step from an origin-symmetric convex body is $C^2$ with positive curvature, and convergence in Hausdorff distance to a full-dimensional limit yields $C^2$ convergence after that step.

## 2. Affine tangents

For a smooth symmetric body put
$$
f_B^K(x)=\frac{n_x\cdot Bx}{n_x\cdot x},\qquad B\in\mathfrak{sl}_n(\mathbb R).
$$
These functions have mean zero by the divergence theorem. The kernel of $B\mapsto f_B^K$ is the Lie algebra of the linear stabilizer: the vector field $x\mapsto Bx$ is tangent to the boundary precisely when its flow preserves $K$. Write $\mathcal T_K$ for the image, equipped with the cone-measure $L^2$ metric.

For $y\in\partial L$ take $u$ normal to $L$ at $y$, so $y=\nabla h(u)$, and define the integral operator from $L^2(\nu_K)$ to $L^2(\nu_L)$ by
$$
A_K f(y)=(n+1)\int (Z_u(x)-1)f(x)\,d\nu_K(x),\qquad
Z_u(x)=\frac{|u\cdot x|}{h(u)}.
$$
It satisfies
$$
A_K f_B^K=f_B^L .
\tag{1}
$$
Indeed, the divergence of $|u\cdot x|Bx$ is $\operatorname{sgn}(u\cdot x)u\cdot Bx$ almost everywhere. Integrating over the body and passing to cone measure gives $(n+1)\int |u\cdot x| f_B^K\,d\nu_K=u\cdot B\nabla h(u)$.

Normalize $K$ by $\operatorname{Cov}(K)=I/(n+2)$, where covariance is for uniform volume. Then the stabilizer lies in $O(n)$. If its dimension is $s$, we have
$$
\dim\mathcal T_K=p+q,\qquad
p=\frac{(n+2)(n-1)}2,\qquad q=\frac{n(n-1)}2-s.
$$
The images of the skew matrices give a $q$-dimensional subspace $\mathcal R_K\subset\mathcal T_K$ orthogonal to all quadratic forms on the boundary. In fact integrating the divergence of $xx^t$ times the vector field $Bx$ gives
$$
\int xx^t f_B^K(x)\,d\nu_K(x)
=\frac1n(B\operatorname{Cov}(K)+\operatorname{Cov}(K)B^t).
$$
In particular this vanishes for skew $B$.

## 3. A regression estimate with a deficit

Fix $u$ and abbreviate $Z=Z_u(X)$, $m=\mathbb E Z^2$, so $\mathbb E Z=1$. The comparison variable $Z_0$ has the law of $n$ times a $\mathrm{Beta}(1,n-1)$ variable. Its first four moments are $1,a,b,c$, with
$$
a=\frac{2n}{n+1},\qquad b=\frac{6n^2}{(n+1)(n+2)},\qquad
c=\frac{24n^3}{(n+1)(n+2)(n+3)} .
$$

First, $Y=RZ$ is below $Y_0=RZ_0$ in convex order, with independent radial factors as above. The density of $Y_0$ is $(1-t/n)^{n-1}$ on $[0,n]$. The density of $Y$ on its support $[0,d]$ is the $(n-1)$st power of a concave nonnegative function by Brunn–Minkowski for sections of $K$. Both laws have mean $n/(n+1)$. If $d\ge n$, the difference of the densities (actual minus comparison) has at most the sign pattern $-,+$, because the concave root is nonnegative at $n$ and the comparison root is affine. Equal masses and means then force equality. If $d<n$, the positive set of the difference is an interval, the difference being nonpositive outside. Subtracting the affine function joining the values of any convex test at the ends of that interval proves the convex-order assertion.

Thus $\delta=a-m\ge0$. Put
$$
\lambda=\frac{b-a}{c-a^2}=\frac{(n+1)(n+3)}{n(5n+6)},\quad
r_0=a-1-\lambda(b-a)=\frac{n^2(n-1)}{(n+1)(n+2)(5n+6)} .
$$
We claim
$$
\mathbb E\big[Z-1-\lambda(Z^2-m)\big]^2
\le r_0+\frac{13}{50}\delta.
\tag{2}
$$
Indeed set $e_j=\mathbb E Z_0^j-\mathbb E Z^j$. The convex-order comparison applied to
$$
\frac{n+4}{n}\lambda^2 t^4-
2\frac{n+3}{n}\lambda t^3+
D\frac{n+2}{n}t^2,\qquad
D=\frac{3(n+3)^2}{2(n+2)(n+4)},
$$
whose second derivative is a nonnegative square times a positive constant, gives $\lambda^2 e_4-2\lambda e_3+D\delta\ge0$. Here $(n+j)\mathbb E Y^j=n\mathbb E Z^j$. Expansion of the left side in (2) now bounds it by
$$
r_0+(D-1-2\lambda+2a\lambda^2)\delta-\lambda^2\delta^2 .
$$
The difference between $13/50$ and the linear coefficient is
$$
\frac{3(160n^3+491n^2+716n+348)}
{50(n+2)(n+4)(5n+6)^2}>0,
$$
proving (2).

## 4. A strict determinant bound

Write $T=n^2-1$ and $\rho=n^2/((n+2)(5n+6))$. Set $\Delta=(n+1)^2\int\delta(u)\,d\nu_L(y)$ where $u$ is the outer normal at $y$. Then
$$
\|A_K\|_{\rm HS}^2=T-\Delta,\qquad
\|A_K|_{\mathcal R_K}\|_{\rm HS}^2\le T\rho+\tfrac{13}{50}\Delta .
\tag{3}
$$
The first identity is the squared kernel integral since $(n+1)^2(a-1)=T$. For the second, on $\mathcal R_K$ we may subtract the quadratic regression term in (2) from the kernel before using Bessel's inequality.

Let $J$ be the determinant of the Gram matrix of the images of an orthonormal basis of $\mathcal T_K$ under $A_K$. It is a squared volume factor. Choose $q$ basis vectors in $\mathcal R_K$. For $\alpha>\beta>0$ Hadamard's inequality and $\log x\le\log t-1+x/t$, with $t=\beta$ on those $q$ vectors and $t=\alpha$ on the other $p$, yield
$$
\log J
\le p(\log\alpha-1)+q(\log\beta-1)
+\frac{T-\Delta}{\alpha}
+\left(\frac1\beta-\frac1\alpha\right)\left(T\rho+\frac{13}{50}\Delta\right).
\tag{4}
$$
The case $J=0$ needs no estimate. We show that
$$
s\le n^2/8\quad\Longrightarrow\quad J\le\theta_n<1
\tag{5}
$$
with $\theta_n$ depending only on the dimension.

For $n\ge5$ take $\alpha=8/5,\ \beta=8/15$. The coefficient of $\Delta$ is negative. Use $q\ge n(3n-4)/8$, $\log(8/5)<0.47001$, $\log(8/15)<-0.6286$ in (4). The resulting upper bound times $200000(n+2)(5n+6)$, written with $t=n-5$, is
$$
-720t^4-267399t^3-3091947t^2-10210245t-6955449 .
$$
For $n=2,3,4$ take $\alpha=3/2,\ \beta=2/5$; the coefficient of $\Delta$ is again negative. Use $q\ge1,2,4$ respectively and $\log(3/2)<0.406,\ \log(2/5)<-0.916$; the upper bounds are less than $-0.75,-0.21,-0.18$ respectively. All logarithm bounds follow for instance by the first eight terms of $2\sum_{j\ge0}v^{2j+1}/(2j+1)$ for $v=(x-1)/(x+1)$, with the geometric tail bound. This proves (5), including its dimensional endpoint.

## 5. Recurrence, with the normalization included

Define $F(K)=T_L L$ where $L=\Gamma K$ and $T_L=((n+2)\operatorname{Cov}(L))^{-1/2}$. The normalized symmetric bodies form a compact space for Hausdorff distance. For example, in each direction the support is at least the standard deviation; it is bounded above by a dimensional constant times that deviation, since the homothetic copy with ratio $1/4$ about an extreme point lies in the outer half of the supporting slab and occupies a fraction $4^{-n}$ of volume. Now use Blaschke compactness and continuity of covariance. The map $F$ is continuous, and $F^j(K)$ on this space agrees with the direct covariance normalization of $\Gamma^j K$ up to an orthogonal factor, as explained below.

Suppose $K$ is recurrent, i.e. $F^{j_i}(K)\to K$ with $j_i\to\infty$. It is a one-step image by compactness, hence smooth to order two and positively curved. Convergence on the returning subsequence holds in $C^2$, by extracting convergent subsequences of the preceding bodies and using the regularizing property in Section 1.

The orthogonal stabilizers of $K_j=F^j K$ are nested, since every orthogonal symmetry of $K_j$ is a symmetry of $L_j=\Gamma K_j$, and commutes with $T_{L_j}$. By recurrence the stabilizers are therefore identical, say $G$ with Lie algebra $\mathfrak g$ of dimension $s$. Fix a basis of $\mathfrak{sl}_n/\mathfrak g$ and let $D_j>0$ denote the Gram determinant of its images under $B\mapsto f_B^{K_j}$. By continuity $D_{j_i}\to D_0>0$.

For an invertible linear change $T'$ the cone measure pushes forward and
$$
f_{T'B(T')^{-1}}^{T' L}(T'y)=f_B^L(y).
$$
The conjugation by $T_{L_j}$ is the identity on $\mathfrak g$ and has determinant one on $\mathfrak{sl}_n$ (it has determinant one on all matrices and fixes scalars). Thus it has determinant one on our quotient. By (1) the exact ratio $D_{j+1}/D_j$ is $J$ from Section 4 for $K_j$. If $s\le n^2/8$, (5) contradicts recurrence. For larger $s$ the group lemma proved in the appendix implies $K$ has a reflection. Hence the companion theorem gives convergence in Banach–Mazur distance to a ball, so that recurrence forces $K$ to be an ellipsoid. Covariance normalization then makes it $B_2^n$.

## 6. Local attraction and convergence

For completeness the ball is locally attracting for $F$. Write $\rho_K=1+f$ in radial coordinates near the unit ball $B$, and use spherical probability measure $\sigma$ in all norms. Isotropy in the chosen normalization gives
$$
\int \theta\theta^t(1+f)^{n+2}\,d\sigma
=\frac In\int (1+f)^n\,d\sigma.
$$
Taking the trace and then the trace-free part shows that the constant and degree-two harmonic projections of $f$ are $O_n(\|f\|_2^2)$ in every fixed norm, for $\|f\|_\infty$ small.

Scale the support of $L=\Gamma K$ by the constant that makes the ball fixed. Polar integration gives
$$
h_{\mathrm{scaled}\ L}(u)
=\frac{\int |u\cdot\theta|(1+f(\theta))^{n+1}\,d\sigma}
{\int |u\cdot\theta|\,d\sigma\ \int(1+f)^n\,d\sigma}
=1+\mathcal A f(u)+O_n(\|f\|_2^2),
\tag{6}
$$
where $\mathcal A=A_B$ under the spherical identification of the two boundaries. Indeed the constant-mode discrepancy is quadratic by the normalization. The expansion holds in $C^1$, since the kernel and its tangential derivative are bounded and the equators have measure zero. A $C^1$ support perturbation $1+g$ has radial function $1+g+O(\|g\|_{C^1}^2)$ uniformly: at normal $u$ the boundary point is $(1+g)u+\nabla_Sg$, whose direction differs from $u$ by $O(\|g\|_{C^1})$. Thus (6) also holds for the radial function. The linear part has zero mean and degree-two component of order $O_n(\|f\|_2^2)$, as follows also from the next paragraph. Hence the additional covariance normalization differs from the identity by $O_n(\|f\|_2^2)$ on this scaled body, preserving (6) for the radial function of $F(K)$.

By the Funk–Hecke theorem $\mathcal A$ is scalar on each spherical harmonic degree. It annihilates constants and odd modes, and is the identity in degree two by (1). By (3) its squared Hilbert–Schmidt norm is at most $n^2-1$. The degree-two space accounts for $p$ of this, leaving at most $n(n-1)/2$. Every even degree at least four has dimension at least
$$
\binom{n+3}4-\binom{n+1}2
=\frac{n(n-1)(n+1)(n+6)}{24}>\frac{n(n-1)}2
$$
by the spherical harmonic dimension formula, also for $n=2$. Thus the remaining operator norm is some $\gamma_n<1$. Formula (6) gives
$$
\|\rho_{F(K)}-1\|_2\le\gamma_n\|f\|_2+O_n(\|f\|_2^2).
$$
On the compact normalized space the radial $L^2$ and uniform topologies coincide, so a sufficiently small $L^2$ neighborhood is attracted to $B$.

Finally each nonempty compact forward limit set of a continuous map of a compact metric space contains a recurrent point: choose a minimal nonempty compact forward-invariant subset by nested intersection, and every point of it belongs to its own forward limit set. Sections 4–5 and the appendix show the recurrent point here can only be $B$. The orbit visits the attracting neighborhood and hence converges to $B$. At any stage normalizing the raw iterate directly rather than step by step changes the normalized result only by an orthogonal transformation: two linear changes sending a given covariance to $I/(n+2)$ differ by a left orthogonal factor. Since $B$ is rotation invariant, this proves both assertions for any starting body.

## Appendix. The stabilizer dimension threshold

We include the representation-theoretic check because a large group need not be transitive on the entire sphere. In particular a diagonal action on several equivalent summands must not be mistaken for independent symmetries.

**Lemma.** Let $G\subset O(n)$ be a closed subgroup preserving a set $K$. If $\dim G>n^2/8$, then $K$ admits a hyperplane reflection.

It suffices to find in the identity component a subgroup acting transitively on the unit sphere of a nonzero subspace and trivially on its orthogonal complement. Indeed invariance of each corresponding fiber then gives the reflection. The following calculations use standard compact Lie algebra structure, real Schur theory, the classification of simple Lie algebras and the Weyl dimension formula. We give the dimension checks explicitly.

### A. Small irreducible modules for one simple ideal

Let a compact simple Lie algebra of dimension $s_0$ act nontrivially and irreducibly on $\mathbb R^r$. Write $c=0,1,3$ for the dimension of the skew commutant according as its real Schur division algebra is $\mathbb R,\mathbb C,\mathbb H$. If
$$
s_0+c>r^2/8,
\tag{7}
$$
then the possible images are contained in the following list, all transitive on the sphere:

* $\mathfrak{so}(r)$ in its natural action;
* $\mathfrak{su}(k)$ on $\mathbb C^k$ ($k\ge3$), or $\mathfrak{sp}(k)$ on $\mathbb H^k$ ($k\ge1$);
* $\mathfrak g_2$ on $\mathbb R^7$, $\mathfrak{spin}(7)$ on $\mathbb R^8$, or $\mathfrak{spin}(9)$ on $\mathbb R^{16}$ in the indicated fundamental or spin actions.

For the transitive actions see e.g. [Schlichtkrull–Trapa–Vogan, §§1, 5–7](https://math.mit.edu/~dav/spheres.pdf). Here and below a Lie algebra acting transitively means that its connected group acts transitively.

For verification, let $l$ be the complex dimension of an irreducible constituent in the complexification. Then $r=l$ for real type and $r=2l$ for complex and quaternionic types. We need only $l<\sqrt{8(s_0+3)}$. By the Weyl dimension formula dimensions are nondecreasing in each fundamental-weight coefficient. The following checks include low-rank coincidences.

1. For $\mathfrak{su}(k)$, $s_0=k^2-1$. For $k=2$ the complex dimensions to check are $2$ through $6$, with even dimensions quaternionic and odd dimensions real; only $2,3$ give (7). For $k=3$ the weights $(a,b)$ have dimensions $(a+1)(b+1)(a+b+2)/2$, leaving only $3,6,8$ to check. The $6$ is complex type and the $8$ is real with equality rather than strict inequality in (7). For $k\ge4$ the cutoff is at most $3k$. The fundamental dimensions $\binom{k}{j}$ leave only the natural and dual modules, and second exterior powers and duals for $k\le6$. For a sum of two surviving fundamental weights, the only additional possibilities below the cutoff are twice the first or last weight for $k=4$: two end weights of opposite type give $k^2-1$, and twice an end weight gives $k(k+1)/2$. For the checks involving the second weight or its dual ($4\le k\le6$), the dimensions up to duality are
$$
k(k^2-1)/3,\quad k(k+1)(k-2)/2,\quad
k^2(k^2-1)/12,\quad k^2(k+1)(k-3)/4,
$$
all at least $3k$. Three times an end weight already gives $\binom{k+2}3$. The second exterior power for $k=4$ is the real six-dimensional orthogonal action; the other extra cases are complex type and fail (7).

2. For $\mathfrak{so}(k)$, $k\ge7$, the cutoff is below $2k$. Apart from the natural representation, exterior fundamentals have dimension at least $\binom k2$. Spin or half-spin dimensions are $2^{(k-1)/2}$ for odd $k$ or $2^{k/2-1}$ for even $k$, leaving $k=7,8,9,10$. No sum of two surviving weights occurs: twice the vector weight gives $(k-1)(k+2)/2$, vector plus spin gives $(k-1)$ times the spin dimension, twice a spin weight gives $\binom{k}{\lfloor k/2\rfloor}$ for odd $k$ or half this for even $k$, and the two distinct half-spin weights sum to a module of dimension $\binom{k}{k/2-1}$. These all exceed the cutoff. The $k=8$ half-spin actions have full image $\mathfrak{so}(8)$; the $k=10$ half-spin is complex type and fails (7). The remaining two spin actions are on the list.

3. For $\mathfrak{sp}(k)$, $k\ge2$, the dimension is $k(2k+1)$ and the cutoff is below $4k+3$. Besides the natural quaternionic module, fundamental dimensions are $\binom{2k}j-\binom{2k}{j-2}$ for $2\le j\le k$. Their minimum is $2k^2-k-1$: the sequence has decreasing successive ratios, so compare the ends, the final term being the Catalan number $\frac1{k+2}\binom{2k+2}{k+1}$, at least the first by induction. For $k\ge4$ all these exceed $4k+3$, and for $k=3$ both are $14>\sqrt{192}$. For $k=2$ the extra fundamental is the natural action of $\mathfrak{so}(5)$. Twice the first weight gives the adjoint, of dimension $k(2k+1)$, below the cutoff only for $k=2$, when it fails (7). In that rank the remaining minimal checks (the sum of the two weights, twice the second, three times the first) have dimensions $16,14,20$.

4. For $G_2,F_4,E_6,E_7,E_8$, the smallest nontrivial complex dimensions are $7,26,27,56,248$, respectively; see [Burness–Liebeck–Shalev, Lemma 3.6](https://seis.bristol.ac.uk/~tb13602/docs/Lie_length_13.pdf#page=8). With Lie dimensions $14,52,78,133,248$ only $G_2$ needs a further check: its other fundamental has dimension $14$, and twice the first weight has dimension $27$.

This establishes the list.

### B. Combining the ideals

Decompose $\mathbb R^n$ orthogonally into irreducible real modules $W$ of $G^\circ$, of dimensions $d$. For each simple ideal of the Lie algebra, divide its dimension equally among all summands on which it acts nontrivially. On each $W$ also count the dimension of the image of the center there (at most one by real Schur theory). The sum of these allocated dimensions is at least $\dim G$ since the center acts faithfully on the total space. We claim that if there is no subgroup as in the first paragraph of the lemma then each allocation is at most $nd/8$.

* If only the center acts on $W$, then $d=1$ with zero action or $d=2$ with allocation one. In the latter case $n\ge4$ unless the rotation acts on this plane alone, which was excluded.

* Suppose some simple ideal acts irreducibly on $W$. Its centralizer in the orthogonal Lie algebra has dimension $c$, so the allocation is at most $s_0+c$. If this is above $d^2/8$, part A shows the ideal is transitive. It must then act also on another summand, so its share here is at most $s_0/2$. For the full $\mathfrak{so}(d)$ action this requires $n-d\ge d$, since the nonzero action on the complement embeds the simple ideal into $\mathfrak{so}(n-d)$. Thus $s_0/2\le nd/8$. For $\mathfrak{su}(k)$, $d=2k$, the charge is at most $(k^2+1)/2\le d(d+1)/8$. For $\mathfrak{sp}(k)$ with $k\ge2$ it is at most $k^2+k/2+3\le 2k^2=d^2/8$. For $\mathfrak{sp}(1)$ on $\mathbb R^4$ the commuting image lies in another $\mathfrak{sp}(1)$. It is at most one-dimensional or the full second algebra, in which latter case that transitive ideal must also be shared. The total is at most three and $n\ge4+3=7$. For $G_2$ the share is at most seven with $n\ge8$, for $\mathfrak{spin}(7)$ it is at most $21/2$ with $n\ge8+7$ by the complementary embedding, and for $\mathfrak{spin}(9)$ it is at most $18$ with $d=16$. The three skew commutants are zero, so all bounds fit $nd/8$.

* Otherwise choose any nontrivially acting simple ideal. Its restriction on $W$ is $m\ge2$ copies of one real irreducible module of dimension $r$, since the isotypic subspaces are invariant under all commuting ideals and the center. Then $d=rm$. For real, complex or quaternionic Schur type respectively the other ideals and the center act through $\mathfrak{so}(m),\mathfrak u(m)$ or $\mathfrak{sp}(m)$. Accordingly the **full** image dimension on $W$ is bounded above by one of
$$
\frac{r(r-1)}2+\frac{m(m-1)}2,\qquad
\frac{r^2}4-1+m^2,\qquad
\frac{r(r+2)}8+m(2m+1).
$$
These are at most $r^2m^2/8$ for $r\ge3,4,8$, respectively, by direct comparison for $m\ge2$. Here simplicity removes the scalar part in the complex case. This leaves only the case where **every** nontrivially acting simple ideal has $r=4$ and quaternionic type.

* In this last case all such ideals are $\mathfrak{sp}(1)$ acting by their complex two-dimensional modules. With $k$ such ideals the total charge is at most $3k+1$. The constituents of the complexification are tensor products of those $k$ modules, possibly twisted by a central character, so $d\ge 2^k$ and also $d\ge8$. For $k=3$ the threefold tensor product has quaternionic type before twisting, so cannot have a real form even after twisting (a nontrivial central character is not self-conjugate). Hence $d\ge16$ then. These bounds give $3k+1\le d^2/8$ in every case.

Summing the claimed allocations gives $\dim G\le\sum_W nd/8=n^2/8$. This proves the lemma and completes the argument.
