# A sharp projection-body lower bound for the leading Schneider–Janson coefficient

Research draft. Proposed proof, pending independent review.

## 1. Main inequality and scope

Let $K$ be a convex body (compact, convex, with nonempty interior) in $\mathbb R^n$, $n\ge2$. Write $V=|K|$ and use $|\cdot|$ for volume in the ambient dimension. Define
$$
 D_mK=\{(x_1,\ldots,x_m):K\cap(K+x_1)\cap\cdots\cap(K+x_m)\ne\varnothing\},
 \qquad \delta_m(K)=|D_mK|/V^m .
$$
Let $\Pi K$ denote the projection body, with support function $h_{\Pi K}(u)=|\operatorname{proj}_{u^\perp}K|_{n-1}$ on the unit sphere.

In the convention of [Schneider, *Mixed functionals of convex bodies*, (18), (30)](https://doi.org/10.1007/s004540010054), set
$$
 \beta(K)=V^{(0)}_{n-1,\ldots,n-1}(K,\ldots,K).
$$
Equivalently, $\beta(K)$ is the coefficient of $\prod_{i=1}^n t_i^{n-1}$ in the integral over translations of the indicator of nonempty common intersection of $t_1K,\ldots,t_nK$ (first body fixed, the other $n-1$ translated independently). This normalization is important: [Schneider, *Simplices*, pp. 7–8](https://home.mathematik.uni-freiburg.de/rschnei/Simplices.pdf#page=8) gives
$$
 \lim_{m\to\infty}\frac{\delta_m(K)}{m^n}=\frac{\beta(K)}{n!V^{n-1}}.
 \tag{1}
$$

**Theorem.** Without any symmetry assumption,
$$
 \boxed{\qquad \beta(K)\ \ge\ \frac{n!}{2^n}\,|\Pi K| .\qquad}
 \tag{2}
$$
The constant is sharp: there is equality for all centrally symmetric bodies. No converse on equality is needed or asserted.

The centrally symmetric identity is classical. The issue in (2) is that the orientation of the area measure matters on the left, while it is discarded on the right. The proof uses a rank bound on independent Mellin–Barnes solutions of a Gale-dual hypergeometric system, not an assumption that Steiner symmetrization decreases $\delta_m$. For the failure of that monotonicity and the distinct polar theorem see [Haddad–Langharst–Livshyts–Putterman, Theorem 1 and Proposition 4](https://arxiv.org/pdf/2503.06191).

**Consequences using external Petty results.** Put $\kappa_j=|B_2^j|$. With the projection-volume inputs specified in §5, (2) gives, for every $n\ge3$,
$$
 \lim_{m\to\infty}\frac{\delta_m(K)}{m^n}
 \ \ge\ 2^{-n}\kappa_{n-1}^{\,n}\kappa_n^{\,2-n},
 \tag{3}
$$
with equality precisely for ellipsoids. In dimension three this yields **every** order $m\ge2$ of Schneider's conjectured minimum, including uniqueness up to affine equivalence. These consequences are conditional on the corresponding external projection-volume preprints, not independently verified proofs of their theorems. Neither (2) nor the reduction of the three-dimensional problem uses those preprints.

## 2. A Gale inequality from Mellin–Barnes rank

Let $B=(b_1,\ldots,b_N)$ be a real $n\times N$ matrix of rank $n$ with $\sum_i b_i=0$. Let $w\in\mathbb R^n$ avoid all proper spans of subsets of columns. Write $B_I$ for the column submatrix ordered by $I$, and $>0$ for coordinatewise strict positivity. Then
$$
 \sum_{\substack{|I|=n,\ \det B_I\ne0\\ B_I^{-1}w>0}}|\det B_I|
 \ \ge\ 2^{-n}\sum_{|I|=n}|\det B_I|.
 \tag{4}
$$
The left side is independent of such $w$.

Here is the reduction to existing results, to make the origin of the inequality explicit. The rank and Mellin–Barnes facts below are from [Beukers, *Monodromy of $A$-hypergeometric functions*, Theorems 1.1 and 3.1, Corollary 4.2, Proposition 4.3, and §§2–4](https://arxiv.org/pdf/1101.0493); in particular, the coset bound is already a direct consequence of that work.

First take a rational matrix and clear denominators. Change the basis in the range to a lattice basis of the column lattice, applying the same transformation to $w$. This rescales both sides equally. Now $B\mathbb Z^N=\mathbb Z^n$, so the integer row lattice of $B$ is primitive: the map $B$ has an integer right inverse and its transpose splits. Choose an integer matrix $A:\mathbb Z^N\to\mathbb Z^{r}$, $r=N-n$, identifying the quotient by this row lattice with $\mathbb Z^r$. Its columns $a_i$ generate $\mathbb Z^r$ and lie on the affine hyperplane $h=1$ for a primitive integral linear form $h$, since coordinate sum descends to the quotient. The rows of $B$ form a lattice basis of the relations among the $a_i$. We may at this stage assume $r\ge2$ and the $a_i$ pairwise distinct; the approximation at the end removes both restrictions.

Let $D$ be the normalized $(r-1)$-volume of the convex hull of the $a_i$ in $h=1$, with a unimodular simplex of volume one. It is exactly the left side of (4). Indeed take heights $c\in\mathbb R^N$ with $Bc=w$. For $J=I^c$ and $\det B_I\ne0$, the columns $a_j$, $j\in J$, form a basis, and
$$
 |\det A_J|=|\det B_I|.
$$
One way to see both assertions is to quotient $\mathbb Z^N$ by the rows of $B$ and the unit vectors with labels in $J$, in either order; the two indices agree. The linear functional $\ell$ interpolating $c_j$ at these $a_j$ gives residuals $c_i-\ell(a_i)$ on $I$ exactly $B_I^{-1}w$. Thus positivity characterizes lower maximal simplices. Genericity of $w$ rules out zero residuals and nonsimplicial lower facets, since each projected full-dimensional lower cell contains an affine basis. The lower triangulation sums to $D$, as claimed.

Consider the open zonotope
$$
 Z_B=\left\{\tfrac14\sum_{i=1}^N t_i b_i:-1<t_i<1\right\}.
$$
For **every** $\tau\in\mathbb R^n$,
$$
 \#\big((\tau+\mathbb Z^n)\cap Z_B\big)\le D .
 \tag{5}
$$
To check the hypotheses, choose real $\gamma_i<0$ generically, so that $\alpha=A\gamma$ is nonresonant, even totally nonresonant: avoid all integer translates of the finitely many hyperplanes spanned by $r-1$ independent columns. This is possible by surjectivity. Use the contour with real part zero in Beukers' Theorem 3.1. Lift $2\pi\tau$ to an argument vector $\theta$ with $B\theta=2\pi\tau$. For each $\tau+z$ counted in (5) choose $k\in\mathbb Z^N$ with $Bk=z$ and use $\theta+2\pi k$. These are arguments for the same base point in $(\mathbb C^*)^N$ with arbitrary common positive moduli. They satisfy the strict convergence condition of Corollary 4.2 and give local solutions by Theorem 3.1. The points of $Z_B$ are distinct, so the solutions are independent by Proposition 4.3. The moduli can be chosen to put the base point off the singular locus, since the positive real torus with these fixed phases is Zariski dense. The GKZ–Adolphson rank theorem (Beukers' Theorem 1.1) gives rank $D$. This proves (5); existence of a full Mellin–Barnes basis is **not** required.

Integrating (5) over $\tau\in[0,1)^n$ gives $D\ge |Z_B|$. By the volume formula for zonotopes, $|Z_B|=2^{-n}\sum_{|I|=n}|\det B_I|$ since the generating segments have directions $b_i/2$. This is (4).

For passage to arbitrary real $B$, append a zero column if necessary so $N\ge n+2$. It has no effect on either sum. Approximate by rational balanced matrices of rank $n$ with no $e_i-e_j$ in their row spaces, so that their corresponding $a_i$ are distinct. This avoidance is dense: the row spaces are $n$-planes in $\mathbf 1^\perp$ of dimension $N-1>n$, and each exclusion removes a proper algebraic subset. Choose generic $w'$ tending to the prescribed $w$ along the approximants. Every originally nonsingular minor has eventually the same inverse-image signs, and the terms at singular minors are bounded by determinants tending to zero. This proves (4) and, by taking the same approximants for different $w$, the asserted independence.

## 3. From columns to the leading coefficient

We include an elementary bookkeeping proof of the coefficient identity used here. For a polytope $K$ let $u_i$ be its outward unit facet normals and $s_i$ the corresponding facet areas. Set $b_i=s_i u_i$. These span and sum to zero by boundedness and the divergence theorem.

Consider $k=m+1$ translated copies with the first fixed. Maximize $w\cdot z$ on the common intersection, taking $w$ generic as in §2. An intersection is called feasible if nonempty. For Lebesgue-almost every tuple of translations, whenever it is feasible it has a unique maximizing vertex. Indeed genericity excludes constancy along any edge; lower-dimensional feasibility has measure zero since the parameters for interior intersection are the interior of the image of $K^k$ under the difference map $(p_1,\ldots,p_k)\mapsto(p_1-p_j)_{j>1}$.

Let $F_i$ be the face of the $i$th body whose relative interior contains this vertex, allowing the full body. The sum of face codimensions is at most $n$: for any prescribed faces with larger sum the difference map on their product has image of dimension less than $(k-1)n$. It is at least $n$ because active normals span at a vertex. Their normal spaces thus form a direct sum. The vertex-maximizing condition depends just on the faces (membership of $w$ in the sum of their outer normal cones). For each allowable tuple of faces the difference map on the product of relative interiors is injective, as their parallel tangent spaces have zero common intersection. It gives precisely the translations of this type, up to null sets. Distinct tuples do not double count by uniqueness of the maximum. These arguments also apply with independently scaled bodies: the contribution of the tuple is multiplied by $\prod t_i^{\dim F_i}$.

Group the contributions by the subset of bodies with positive codimension. Any full-body factor contributes exactly $V$, by integrating its unconstrained translation after fixing an active body as anchor (changing anchors is volume preserving). Consequently there are coefficients $c_j(K)$ independent of $k$ such that
$$
 \delta_m(K)=\sum_{j=1}^n\binom{m+1}{j}c_j(K),\qquad
 c_1=1,\qquad c_2=|DK|/V-2,\qquad c_n=\beta(K)/V^{n-1}.
 \tag{6}
$$
Here $\delta_0=1$ by convention and the first two coefficients follow at $k=1,2$. For $j=n$ each active face must be a facet, giving the asserted multidegree. If the ordered $n$ facets have unit normals $u_{i_1},\ldots,u_{i_n}$, the absolute Jacobian of the difference map on their tangent spaces is $|\det(u_{i_1},\ldots,u_{i_n})|$. To see this, augment the differences by the $n$ normal coordinates $u_{i_j}\cdot p_j$. In orthonormal tangent and normal coordinates the determinant of the augmented map is the desired Jacobian. In coordinates given by $p_1$ and all differences, it is the displayed determinant. The condition on $w$ selects the positive bases; all $n!$ orderings contribute. Hence
$$
 \beta(K)=n!\sum_{\substack{|I|=n,\ \det B_I\ne0\\B_I^{-1}w>0}}|\det B_I|.
 \tag{7}
$$
By Cauchy's projection formula $\Pi K=\sum_i[-b_i/2,b_i/2]$, of volume $\sum_{|I|=n}|\det B_I|$. Equations (4) and (7) give (2).

All fixed-order difference volumes are continuous under Hausdorff convergence of convex bodies by the product-and-linear-image description. The coefficients in (6) are continuous by triangular inversion at $k=1,\ldots,n$, as is the multivariate coefficient defining $\beta$ by polynomial interpolation. Projection bodies also vary continuously. Thus (6) and (2) extend by approximation. For a centrally symmetric polytope the nonzero minors come in sign orbits of size $2^n$ with the same weight, exactly one choice per orbit positive for $w$; symmetric approximation proves the equality assertion in general.

## 4. Low-dimensional comparison with prior work

In dimension three, the inequality in (2) can also be deduced from [Wannerer, *An intersection product for the polytope algebra*, §9, Theorem 9.2](https://doi.org/10.4153/S0008414X26102697). Indeed let $E$ have area measure equal to the even part of that of $K$, and write $B$ for the trilinear-on-area-measures mixed functional with $B(K,K,K)=\beta(K)$. The normalization (9.1) there is the coefficient used here (orthogonal projection onto the diagonal complement followed by passage to differences has volume factor $n^{n/2}$). Write $z=B(E,E,E)=B(K,E,E)>0$ and $w_0=B(K,-K,E)=B(K,K,-K)$ by simultaneous reflection. The cited inequality with one centrally symmetric reference $E$ gives $z^2\ge w_0 z$. But $4z=\beta(K)+3w_0$, so $\beta(K)\ge z=3!|\Pi K|/8$. Thus we do not rely on a priority claim for the three-dimensional reduction alone. The argument of §§2–3 proves the inequality in all dimensions without symmetric reference slots.

## 5. Consequences and external inputs

For $n=3$ use [Chen–Feng–Li–Xi–Xu, *Petty's conjectured projection inequality in dimension three*, Theorem 1.1](https://archive.ymsc.tsinghua.edu.cn/pacm_download/741/12780-pettyinequality.pdf). For $n\ge4$ use [*Petty's projection-volume conjecture in dimensions at least four*, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Pettys-projection-volume-conjecture-in-dimensions-at-least-four-September-24-2026/paper.pdf). The exact input from these 2026 preprints is
$$
 P(K):=|\Pi K|/V^{n-1}\ \ge\ \kappa_{n-1}^{\,n}\kappa_n^{\,2-n}=P(B_2^n)
$$
for all convex bodies in the indicated dimension, equality only for ellipsoids; this is **not** the classical polar-projection inequality. Equations (1)–(2) give (3), with equality for ellipsoids by central symmetry and only for them by this input.

For $n=3$, $c_2\ge6$ by Brunn–Minkowski, with equality for centrally symmetric bodies. Thus (6) gives for every $m\ge2$
$$
 \delta_m(K)-\delta_m(B_2^3)
 \ \ge\ \binom{m+1}{2}(|DK|/V-8)
 +\tfrac34\binom{m+1}{3}\big(P(K)-P(B_2^3)\big).
$$
Only the three-dimensional input is needed to conclude the sharp minimum and ellipsoid equality here. For $n\ge4$, (3) deals with the leading coefficient. For each fixed nonellipsoid it implies a strict comparison for all sufficiently large orders depending on that body. A threshold uniform over all bodies, or the finite-order conjecture in general, does not follow from a leading-coefficient comparison alone.
