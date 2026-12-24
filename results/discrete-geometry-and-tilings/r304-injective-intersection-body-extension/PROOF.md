# An injective extension of the intersection body operator

Research note, 13 December 2026. See the [review report](../../../review/reports/r304.md) for proof scope and prior work.

## Statement and source

Richard Gardner's question in P. Spencer, [*List of Proposed Problems for the August 2013 AIM Meeting on Sections of Convex Bodies*, §6, p. 3](https://aimath.org/pastworkshops/sectionsconvexproblems.pdf#page=3) (see also the [workshop page](https://aimath.org/pastworkshops/sectionsconvex.html)), concerns a continuous affine-compatible map from convex bodies to origin-symmetric convex bodies, injective modulo translations and central reflection, agreeing with the intersection body operator $I$. Throughout this note a convex body is compact and convex with nonempty interior, and continuity means Hausdorff continuity.

**Conventions matter.** The problem list uses “affine invariant” without an equation and the restriction class in its last formula is not clearly specified. We take agreement with $I$ on the origin-symmetric class, and the precise affine transformation rule forced there by $I$ itself. Literal invariance $F(AK)=F(K)$ is impossible even for dilates of balls. Requiring agreement with the usual central-section operation on all bodies containing the origin is likewise impossible: translating a ball generally changes its central sections. We answer the nontrivial extension problem with these conventions explicit.

**Theorem.** For every $n\ge3$ there exists a continuous map $F$ from all convex bodies in $\mathbb R^n$ to origin-symmetric convex bodies such that

1. $F(S)=IS$ if $S=-S$, where $\rho_{IS}(u)=|S\cap u^\perp|_{n-1}$ for unit $u$;
2. $F(AK+t)=|\det A|A^{-T}F(K)$ for every invertible $A$ and translation $t$;
3. $F(K)=F(L)$ if and only if $K=t\pm L$ for some $t$.

For $n=2$ this is impossible, since $S\mapsto IS$ is a quarter-turn followed by dilation by two on origin-symmetric bodies. Its range already exhausts the allowed target, leaving no value for a triangle. In dimension one, $I$ does not even separate centered intervals.

This is an existence theorem, not an assertion that any particular geometric candidate such as the maximal-section body is injective. The latter fails by [Gardner, Ryabogin, Yaskin and Zvavitch](https://arxiv.org/abs/1101.3364). We impose no valuation or monotonicity axiom. We use two classical facts, Busemann's convexity theorem and Funk's section theorem: on origin-symmetric convex bodies, $I$ is convex-body-valued and injective (see the introduction of the same reference).

## 1. A recognizable property of the prescribed values

Write $h_C$ for the support function of $C$, and $C^\circ$ for its polar when $0$ is in its interior. All differentiability assertions below refer to functions on $S^{n-1}$.

**Lemma.** For $S=-S$, the support function $h_{(IS)^\circ}=1/\rho_{IS}$ fails to be differentiable at at most countably many directions.

Indeed, the singular set of $h_{S^\circ}$ is $\sigma$-finite for $\mathcal H^{n-2}$. Here is an elementary verification. At a singular normal there are two different support points. Group such normals by a pair of small rational balls meeting the support face, with radii less than $1/100$ of the distance of the ball centers. With $a$ the unit direction of the difference of these centers, every normal $x$ in the group satisfies $|x\cdot a|\le 1/50$. Moreover, for two normals $x,y$ in the group,
$$
 |(x-y)\cdot a|\le |x-y|/50.
$$
This follows by monotonicity of the support correspondence: use support points in opposite balls at $x,y$, then interchange the balls. Split the group into finitely many patches $|x-b|\le 1/10$ with unit $b\perp a$. Then $|(x-y)\cdot b|\le |x-y|/10$ by $(x-y)\cdot(x+y)=0$. Projection onto $\{a,b\}^\perp$ is bi-Lipschitz on each patch, proving the claim.

The Lipschitz function $\rho_S^{n-1}=h_{S^\circ}^{1-n}$ has singular set contained in the same set. Distinct equators (identifying antipodal normals) intersect in $\mathcal H^{n-2}$-null sets. Consequently at most countably many of them meet this singular set in positive $\mathcal H^{n-2}$-measure. At every other equator, the formula
$$
 \rho_{IS}(u)=\frac{1}{n-1}\int_{S^{n-1}\cap u^\perp}\rho_S(v)^{n-1}\,d\mathcal H^{n-2}(v)
$$
can be differentiated by moving a fixed equator with a smooth local family of rotations. The first-order remainder divided by displacement tends pointwise a.e. to zero and is uniformly bounded by Lipschitz continuity. Dominated convergence gives differentiability, preserved on taking the reciprocal. This proves the lemma.

## 2. A normal form with only two spherical harmonic constraints

Let $\Pi_j$ be the degree-$j$ orthogonal spherical harmonic projection for spherical probability measure $\sigma$. Call a symmetric body $Y$ normalized if
$$
 \int h_Y\,d\sigma=1,\qquad \Pi_2 h_Y=0.
$$
There is a unique symmetric positive definite $B(Y)$ such that $B(Y)Y$ is normalized. It depends continuously on $Y$, and any two normalized linear images of one body differ by an orthogonal transformation **of the corresponding maps**: if $C_1Y,C_2Y$ are normalized, then $C_2=R C_1$ for some orthogonal $R$.

To check this, minimize $m(C)=\int h_Y(C^Tu)\,d\sigma(u)$ on positive definite symmetric matrices of determinant one. The body contains a ball, so $m(C)\ge c\|C\|$; this gives existence and local compactness of minimizers. Uniqueness follows by averaging two distinct minimizers: their mean has determinant strictly greater than one by strict concavity of log determinant, and can be scaled down to lower $m$. By polar decomposition this minimizes also over all $|\det C|=1$, up to left orthogonal multiplication. For a body $Z$ and symmetric $H$, the derivative at zero of the mean support of $e^{tH}Z$ is
$$
 \int h_Z(u)((n+1)u^THu-\operatorname{tr}H)\,d\sigma(u);
$$
indeed the spherical substitution has weight $|\det e^{-tH}||e^{-tH}u|^{-n-1}$. Thus the minimum has vanishing degree two. Conversely, when the degree two vanishes the derivative from the identity towards a positive definite symmetric determinant-one $C$ is $m_Z(I)\operatorname{tr}(C-I)/n\ge0$. Convexity of mean support in the matrix gives minimality. Rescale to mean one. These arguments and uniqueness give the asserted map identity and continuity by compactness.

For any $K$ form $S=(K-K)/2$, $Y=(IS)^\circ$, $B=B(Y)$ and
$$
 D(C)=|\det C|^{-1/(n-1)}C,\qquad
 X=D(B)(K-\operatorname{centroid} K).
$$
The map $D$ inverts $A\mapsto A/|\det A|$. Section volume change of variables gives $I(AS)=|\det A|A^{-T}IS$, so
$$
 Z(X):=\left(I\left(\frac{X-X}{2}\right)\right)^\circ=BY
$$
is normalized. Moreover, changing $K$ to $AK+t$ changes $B$ to $B'$ with $B'(A/|\det A|)=RB$ and $X$ to $RX$ for that same orthogonal $R$.

It thus suffices to construct an $O(n)$-equivariant continuous map $X\mapsto W(X)$ on these centered inputs with normalized $Z(X)$, whose values are normalized symmetric bodies, equal to $Z(X)$ on symmetric $X$, and which separates $X$ up to sign.

## 3. Two harmonic constructions

Set $g=h_X$, $g_j=\Pi_jg$. We identify each harmonic with its unique homogeneous harmonic polynomial. The odd $g_l$ are all zero precisely on symmetric inputs.

First, there exists a continuous family $P_t$, $0<t\le1$, of equivariant averaging operators on support functions, preserving both normalization conditions and symmetry, with polynomial outputs and $P_t h\to h$ uniformly as $t\downarrow0$. One explicit choice at $t=1/N$ is the average of $h(R^{-1}u)$ over $O(n)$ with Haar density proportional to $(n+\operatorname{tr}R)^N$; interpolate linearly between successive choices. The densities are conjugation invariant and concentrate at the identity, and averages of support functions are support functions. For completeness, on the complex degree-$j$ harmonics with $j>N$ this averaging annihilates $(x_1+i x_2)^j$ by averaging $R$ under right multiplication by rotations in the first two coordinates: the density has trigonometric degree at most $N$. It thus kills the entire degree-$j$ space by equivariance and irreducibility of spherical harmonics under $O(n)$. Equivalently, the orthogonal translates span: their powers correspond up to scaling to all nonzero complex vectors $v$ with $v\cdot v=0$; under the polynomial differential pairing an orthogonal harmonic would vanish on this quadric and be divisible by $\sum_i x_i^2$, hence zero by harmonic decomposition. This proves the stated finite cutoff.

Second, construct a smooth even function $T=T(X)$ with degrees at least four, encoding all of $g$ when $X$ is asymmetric. Enumerate all triples
$$
 (l,j,s),\quad l\ge1\ \text{odd},\quad j\ge0,\quad s\ge1
$$
as triples of index $a=1,2,\ldots$ in order of increasing sum and then lexicographically. At index $a$ take the smallest positive $d\equiv j\bmod 2$ for which $N_a=dl+j\ge4$ exceeds all previously used degrees. Put
$$
 T_a=\Pi_{N_a}(g_l^d g_j),\qquad
 T=\sum_{a\ge1} 2^{-a-2}\,\frac{T_a}{1+\|T_a\|_{C^{a+2}}}.
$$
Use invariant sphere $C^r$ norms, sums of sup norms of covariant derivatives through order $r$. The series is continuous in every $C^r$ norm by uniform tail convergence; $\|T\|_{C^2}\le1/4$. It is equivariant, vanishes on symmetric inputs, and is unchanged by $X\mapsto-X$.

If the tails of these harmonic coefficients agree for two asymmetric inputs, then $X'=\pm X$. Indeed $U\mapsto U/(1+\|U\|)$ is injective, so all sufficiently late $T_a$ agree. In
$$
 \mathcal R=\mathbb C[x_1,\ldots,x_n]/(\textstyle\sum_i x_i^2)
$$
the class of a homogeneous polynomial agrees with that of its top harmonic, and the map is injective on homogeneous harmonics by harmonic decomposition. This ring is a domain since the quadratic form has rank $n\ge3$ and cannot factor into linear forms. Fix any odd $l$ with $g_l\ne0$. Taking $j=l$ at a sufficiently late index yields equality of the $(d+1)$-st powers of $g_l$ and $g'_l$ in $\mathcal R$. Factoring the difference of powers shows the classes differ by a root of unity. By harmonic injectivity and reality that root is a sign $\epsilon$. For every $j$ choose a sufficiently late occurrence of $(l,j,s)$, cancel $g_l^d$, and obtain $g'_j=\epsilon^j g_j$. Completeness gives the claim.

## 4. Making the asymmetric range disjoint

For odd $l$ put
$$
 b_l=2^{-l}\min(1,\|g_l\|_\infty),\qquad
 \delta=\max_l b_l,\qquad \tau=\delta+\|T\|_{C^2}\le 3/4 .
$$
These are continuous and $\delta=0$ exactly on symmetric inputs. On asymmetric inputs define $c_l=(b_l-\delta/2)_+$; only finitely many are nonzero, locally uniformly there, and at least one is positive. Write
$$
 J=\sum_l c_l|g_l|,\qquad
 L=(\Pi_0+\Pi_2)J,\qquad
 M=\frac{J-L}{1+\|L\|_{C^2}+\sum_l c_l\|g_l\|_{C^2}} .
$$
Then $\|M\|_\infty\le1$, it has vanishing degrees zero and two, and $1+M$ is a support function. In fact $\|p\|_{C^2}\pm p$ are support functions for even $C^2$ functions $p$ by the criterion $\nabla^2 h+h\,\mathrm{Id}\ge0$ for convexity of the one-homogeneous extension. For odd $p$ the same conclusion holds: the extension is convex off the origin along lines and the value is nonnegative on the sphere, giving convexity also on lines through the origin. Taking the maximum for the two signs gives $\|p\|_{C^2}+|p|$, and adding the terms proves the assertion.

Define $h_{W(X)}=h_{Z(X)}$ on symmetric inputs, and otherwise define
$$
 h_{W(X)}
 =
 (1-\tau)P_\tau h_{Z(X)}+\tau
 +\frac{\delta}{4}M+\frac14 T.
$$
This is even and normalized. It is the support function of a body with interior: the last two perturbations cost at most $\delta/4+\|T\|_{C^2}/4=\tau/4$ of the constant ball summand by the support-function criterion just used. All operations are equivariant. At symmetric inputs $\delta,\tau\to0$, $\delta M\to0$ uniformly, and $P_\tau h_{Z(X)}-h_{Z(X)}\to0$ uniformly by contraction and the approximate identity. This proves continuity also across that stratum.

Every active nonzero odd harmonic has a regular zero on the sphere. For example, take its homogeneous harmonic polynomial and a positive point sufficiently close to a nonzero nodal point. The largest ball about the positive point in the positive set has a nonzero contact point with the zero set. The Hopf boundary lemma there gives a nonzero gradient, tangential after radial normalization by homogeneity. Such positive points exist by the strong maximum principle. The regular zero set contains a smooth patch of dimension $n-2\ge1$. On that patch the corresponding absolute value is nondifferentiable. The other absolute values cannot cancel the jump of the directional derivative: at a common zero their jumps are also nonnegative. Hence $h_{W(X)}$ has uncountably many nondifferentiability directions, excluding equality with any symmetric-input value by §1.

Finally, if two asymmetric values agree, the difference between their two weighted absolute-value sums is smooth. Off the finitely many nodal sets this difference locally equals one of finitely many odd polynomials on the sphere. A smooth function with this property is a single one of those polynomials globally. Indeed, the closures of the open sign regions, grouped by the polynomial they give, form a finite closed cover; if two closures meet then all jets of those polynomials coincide there, forcing equality by analyticity. Use connectedness. The difference is even, so is zero. What remains is an equality between two smooth encodings plus spherical polynomials. Thus the harmonic tails of $T$ agree, and §3 applies. On symmetric inputs use Funk's section theorem. This verifies all required properties of $W$.

## 5. Undoing the normalization

Take
$$
 F(K)=\big(B^{-1}W(X)\big)^\circ .
$$
It is continuous, has the desired values on symmetric bodies, and transforms as required by the map identity in §2 and orthogonal equivariance. In particular it is translation and reflection invariant. Since $W(X)$ is normalized, the unique positive definite normalizing matrix of $F(K)^\circ$ is exactly $B$. Equal outputs recover the same $B$, and then the same $W(X)$, hence the same $X$ up to sign. Undoing the common $D(B)$ and the centering proves the theorem.
