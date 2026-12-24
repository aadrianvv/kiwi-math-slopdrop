# Every face dimension for simplex sampling

**Theorem.** Let $d\ge2$, let $P_n$ be the convex hull of $n$ independent points in a fixed nondegenerate $d$-simplex, and in barycentric coordinates give the points density proportional to $\prod_{j=1}^{d+1}x_j^{\alpha_j-1}$, where every $\alpha_j\ge1$. Then, for every $0\le k<d$ and $n\ge d+1$,
$$
 \mathbb E f_k(P_{n+1})>\mathbb E f_k(P_n).
 \tag{1}
$$
In particular this includes uniform sampling. There is no assertion for arbitrary convex bodies or for parameters below one.

The argument uses the [weighted facet proof](SIMPLEX-FACETS.md). The recursion here has the same dimension drops by two as the positive sums for rotationally invariant beta and beta-prime polytopes in [Kabluchko, Thäle and Zaporozhets, Theorems 1.2, 1.5, 1.14 and 1.15](https://arxiv.org/pdf/1805.01338#page=4), who already proved strict monotonicity for every face dimension in those models. The present law is Dirichlet in a simplex, not radial beta in a ball. Instead of an angular average we use a fixed coordinate deletion with a nonnegative weight invariant under rescaling of barycentric coordinates. See also [Reitzner](https://doi.org/10.1016/j.aim.2004.03.006) for general methods for expected face numbers.

## 1. The weighted facet calculation for Dirichlet laws

Replace the independent exponential entries in column $j$ by independent rate-one gamma entries of shape $\alpha_j$. Normalizing each row by its sum gives precisely the density in (1) by the change to total mass and proportions. We claim that the entire weighted version of the facet theorem holds in this model. Throughout this section we use the notation of the [facet proof](SIMPLEX-FACETS.md) and prefix its equation numbers with F.

Keep its reciprocal-knot chart, signs, free variables and geometric Jacobian (F2). Write
$$
 L(t)=\prod_j z_j^{\alpha_j},\qquad
 q(y)=\prod_j\frac{y_j^{\alpha_j-1}}{\Gamma(\alpha_j)}.
$$
The additional powers of $z_j$ from the $d$ row densities replace $Z^{d-1}$ in (F3) by $L^d/Z$. The remaining factors, including $\prod_{i=1}^d q(Y_i)$, are independent of $t$. For the independent cap probability we now have
$$
 F(t)=W(t)/L(t)=\int_B q(y)e^{-z\cdot y}\,dy,\qquad
 F'/F\ge1/(b-t).
 \tag{2}
$$
Indeed the log derivative is again the conditional mean excess $D$ on $\{D>0\}$, with independent gamma variables of shapes $\alpha_j$ and rates $z_j$. Conditioning on all but the coordinate of knot $b$ leaves $D=Y_i-r$. For $r<0$ the mean is at least $\alpha_i/z_i$. For $r\ge0$, the excess given positivity has on $s>0$ density proportional to $(s+r)^{\alpha_i-1}e^{-z_i s}$. Tilting the exponential by this nondecreasing factor cannot reduce its mean, by nonnegative covariance of two increasing functions. This is the step that uses $\alpha_i\ge1$.

In (F5) define the $C_i$ with the extra factor $q(y)$ on the section. They are still positive and finite, independent of $t$, and have equal sums $C$ on the two groups. The differentiation identity now reads
$$
 \partial_t\big(Lq(y)e^{-z\cdot y}\big)
 =L\sum_i\frac{\ell_i}{z_i}\partial_{y_i}\big(y_i q(y)e^{-z\cdot y}\big).
$$
All derivatives in this identity are locally dominated in $t$ by integrable polynomial-growth factors times a decaying exponential; the coordinate fluxes vanish at zero by $\alpha_i>0$. Thus, as in (F5),
$$
 W'=L\sum_i C_i/z_i=(L/Z)R,\qquad
 R=\sum_{i\in P,j\in N}\frac{C_i C_j}{C}(c_i-c_j)\prod_{h\ne i,j}z_h.
 \tag{3}
$$
In particular $R'/R>-(d-1)/(b-t)$ by the same termwise argument as in (F6). The cap probability still runs from zero to one by the diverging coordinates. Changing variables to $w=W(t)$ in the modified (F3) gives
$$
 \binom nd \int_0^1 w^{d-1}(1-w)^{n-d}H(w)\,dw,\qquad
 H(W(t))=F(t)^{-(d-1)}/R(t).
$$
This is finite for each fixed set of knots, since $L^d/Z=\prod_j z_j^{d\alpha_j-1}\le1$. The function $H$ is strictly decreasing by (2) and (3). The order-statistic argument of the facet proof applies unchanged, proving the weighted claim.

## 2. The codimension-two face-count identity

For a deterministic matrix with $n\ge d+1$ positive rows $X_i$ of length $d+1$, normalize each row by its sum and let $Q$ be their convex hull. Write $X'_i$ for the row with the first two coordinates deleted and $Q'$ for the hull after normalizing these shortened rows. Suppose any $d+1$ original rows are independent and any $d-1$ shortened rows are independent. Both statements hold almost surely in our model.

For each facet $J$ of $Q$ use its set of $d$ row indices. The dependence
$$
 \sum_{i\in J}\lambda_i X'_i=0
$$
is unique up to scale and all its coefficients are nonzero. Write $p_J$ for the number of positive coefficients in either choice of sign. For $0\le k\le d-2$ we have
$$
 f_k(Q)=f_k^{\rm prop}(Q')+
 \frac12\sum_{J\text{ facet of }Q}
 \left[\binom{p_J}{d-1-k}+\binom{d-p_J}{d-1-k}\right].
 \tag{4}
$$
Here only proper faces are counted in $Q'$, so its contribution is zero for $k\ge d-2$, including the case $d=2$. A binomial coefficient with lower index larger than the upper index is zero.

For $k\le d-3$, this is [Hinman’s Proposition 4.4](https://arxiv.org/pdf/2401.15361#page=7) in homogeneous coordinates. Slice the cone of row rays at $\sum_{j\ge3}x_j=1$ instead: coordinate deletion is orthogonal projection, and the binomial pair counts the faces lost from each facet by the signs of its unique projected dependence. For $k=d-2$ the formula is ordinary ridge double counting. We include the cone proof to make the weight and its diagonal invariance explicit.

To prove (4), work with the pointed full-dimensional dual cone
$$
 T=\{u:X_i\cdot u\ge0\text{ for all }i\},
 \qquad \pi(u)=(u_1,u_2).
$$
A proper $k$-face $I$ of $Q$ has $k+1$ indices; its dual face $G\subset T$ is specified by equality on $I$, with strict inequalities off $I$ in its relative interior. It has dimension $d-k\ge2$. This correspondence follows by homogenizing affine supporting functionals on the row-sum-one hyperplane. In particular the rays of $G$ correspond to the facets $J$ of $Q$ containing $I$.

The map $\pi$ is an isomorphism on the span of every two-dimensional face of $T$: the $d-1$ active rows have invertible shortened matrix. Hence it is nonzero on every ray, and $\pi G$ is a two-dimensional polyhedral cone. It is either a pointed wedge or the whole plane. Indeed, for a half-plane the preimage in $G$ of the boundary line would be a face mapping onto that line, hence of dimension at least two, containing a two-dimensional face and contradicting the isomorphism. By the same argument, in the wedge case each of the two boundary rays has precisely one ray of $G$ above it.

The whole-plane case holds exactly when some point in the relative interior of $G$ maps to zero. In one direction, add to any relative interior point an element of $G$ with opposite image; in the other use surjectivity on the span. Equivalently, the shortened rows admit a supporting functional zero on $I$ and strictly positive off $I$. These $I$ are precisely the proper $k$-faces of $Q'$. In particular, if $k=d-2$ the shortened rows on $I$ already form a basis so no such functional exists.

In the wedge case count the two boundary rays by their facets. For a ray $u$ of $G$ corresponding to $J$, the nonzero vector $v=\sum_{i\in J}\lambda_i X_i$ is supported on the first two coordinates and annihilates $u$. Its pairing on $G$ has one sign exactly when all coefficients on $J\setminus I$ have the same sign. Sufficiency follows from the defining inequalities. For necessity, for each $j\in J\setminus I$ choose $h$ with $X_i\cdot h=\mathbf1_{\{i=j\}}$ for $i\in J$, possible by independence. Then $u+\varepsilon h\in G$ for sufficiently small $\varepsilon>0$ because all other rows have strict inequalities at $u$. Pairing with $v$ gives $\varepsilon\lambda_j$. Thus the sign criterion is equivalent to $\pi u$ lying on a boundary ray of the image cone, and never holds for a whole-plane image.

Every subset of $k+1$ vertices of a facet is a $k$-face since the facet is a simplex. For fixed $J$, choosing $J\setminus I$ of size $d-1-k$ with one sign gives exactly the two binomial terms in (4). This proves the identity.

## 3. Induction

The weight in brackets in (4) is symmetric in the rows and unchanged under positive row and column scalings, since these preserve the signs of the dependence up to simultaneous reversal. It is bounded and Borel, and can be set to zero on nongeneric tuples. It is positive with positive probability: take the first $d-1$ shortened rows independent and the last in the interior of their positive span. This is a nonempty open event and gives one sign class of size $d-1$. Hence the expectation of the weighted sum strictly increases by §1.

The law for $Q'$ deletes the first two shape parameters by independence before normalization. Its term in (4) is nondecreasing by induction on $d$ when $d-2\ge2$, by constancy of the two endpoints in dimension one, or by the zero convention in (4). Together with the facet case this proves (1).
