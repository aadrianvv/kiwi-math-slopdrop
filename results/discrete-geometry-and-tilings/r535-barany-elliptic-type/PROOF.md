# A maximal affine-area body need not be of elliptic type

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r535.md). This is not peer review or formal verification.

Research manuscript. [Proof and literature review](../../../review/reports/r535.md).

**Question.** Write $\Omega$ for ordinary affine surface area. Given a convex body $C\subset\mathbb R^n$, let $C_a$ maximize $\Omega$ among convex bodies contained in $C$. Must $C_a$ be of elliptic type? This is the **second** question of Bárány recorded by [Schneider, *Affine surface area and convex bodies of elliptic type*, p. 2](https://home.mathematik.uni-freiburg.de/rschnei/Aff.surf.ell.type.pdf#page=2) ([Period. Math. Hungar. 69 (2014), 120–125](https://doi.org/10.1007/s10998-014-0050-3)). We use his definition: the surface area measure has positive continuous density $f$ with respect to spherical area, and $f^{-1/(n+1)}$ is the restriction of a support function.

**Theorem.** In every dimension $n\ge4$ there exist origin-symmetric convex bodies $K$ with real analytic boundary and positive principal curvatures which are **not** of elliptic type, but satisfy, with $c_n>0$,
$$
 \Omega(K)-\Omega(L)\ \ge\ c_n\int_{\mathbb S^{n-1}}(h_K-h_L)\,du
 \qquad\text{for every convex body }L\subseteq K. \tag{1}
$$
Here $h$ denotes the support function and $du$ is spherical area. In particular $K_a=K$ uniquely. The examples have support functions
$$
 h_K(u)=1+(n+1)(1+\eta)\,k^{-4}\cos(k u_1)
 \tag{2}
$$
for any fixed $0<\eta\le1/(64nC_n)$, where $C_n=16\cdot46^{n-1}$, and all sufficiently large integers $k$ depending on $n,\eta$. They approach the unit ball in $C^{3,\alpha}$ support norm for every $0<\alpha<1$.

This supplies the higher-dimensional examples beyond ambient dimension three. The cosine calculation also works in dimension three, which is already covered by the [three-dimensional trace criterion and mixed inequality](../r493-affine-mean-curvature-three/PROOF.md) together with this same example, as noted in [its review](../../../review/reports/r493.md#5-prior-work). Bárány and Prodromou obtained the planar affirmative result. Schneider proved in all dimensions that **if the container is of elliptic type**, then it alone maximizes its inner affine area. These prior directions are summarized also by [Hoehner, p. 2](https://arxiv.org/pdf/2103.00294#page=2). The sufficient condition below includes quantitative hypotheses; it does not assert sufficiency of nonnegative affine mean curvature for an arbitrary smooth container in $n\ge4$. The counterexamples do not answer the separate question of uniqueness for arbitrary containers, [Bárány’s Conjecture 9 as recorded by Böröczky, p. 130](https://real.mtak.hu/86263/1/barany70kotet_VEGLEGES.pdf#page=130).

## 1. A uniform comparison for missing volume

Write $m=n-1$, let $B$ be the Euclidean unit ball and set
$$
 A_b=\nabla^2_{\mathbb S} b+bI
$$
on each tangent space of the unit sphere. We use the elementary support criterion that a $C^2$ function $b$ is a support function exactly when $A_b$ is positive semidefinite everywhere. Indeed the positively one-homogeneous extension has this tangent Hessian at unit vectors and zero radial row and column. Nonnegative Hessian implies convexity on lines avoiding zero, then on all lines by continuity. A finite sublinear function is a support function. Positive definite $A_b$ gives the inverse normal parametrization $u\mapsto b(u)u+\nabla_{\mathbb S} b(u)$ of a positively curved boundary, with tangent derivative $A_b$.

Suppose that
$$
 \tfrac12 I\le A_{h_K}\le 2I. \tag{3}
$$
Then $K=\tfrac12 B+J$ and $K+J'=2B$ for convex compact sets $J,J'$ by applying the support criterion to $h_K-\tfrac12$ and $2-h_K$. In particular at each support point $x(v)$ with unit outer normal $v$, the body $K$ is contained in the ball of radius two centered at $x(v)-2v$: a support point of $J'$ at $v$ must be $2v-x(v)$. Consequently for $y\in K$, $v,w\in\mathbb S^{n-1}$,
$$
 |x(v)-y|^2\le4(h_K(v)-v\cdot y),\qquad
 h_K(w)-w\cdot x(v)\le |w-v|^2. \tag{4}
$$

We claim that, uniformly under (3),
$$
 |K|-|L|\le C_n \int_{\mathbb S^{n-1}} s(v)\,dv,
 \qquad s=h_K-h_L,\quad L\subseteq K, \tag{5}
$$
where $|\cdot|$ on bodies means volume. No common center is assumed: $L$ need not contain the origin. To prove this, for each $s(v)>0$ take the spherical disk $D_v$ of chord radius $\rho_v=\sqrt{s(v)}/4$ centered at $v$. These radii are at most $1/2$ by the diameter bound. For $u\in D_v$ and $y\in L$ put $b=h_K(v)-v\cdot y\ge s(v)$. Then
$$
 h_K(u)-u\cdot y\ge u\cdot(x(v)-y)\ge b-2\rho_v\sqrt b\ge s(v)/2.
$$
Thus $\int_{D_v}s\,du\ge\tfrac12\kappa_m 8^{-m}s(v)^{1+m/2}$, where $\kappa_m$ is the volume of the unit $m$-ball: the orthogonal projection onto $v^\perp$ contains the ball of radius $\rho_v/2$.

Select pairwise disjoint disks $D_w$ such that every $D_v$ meets a selected disk with $\rho_v\le2\rho_w$. For example, process radii in successive dyadic bands from largest to smallest, adding a maximal disjoint family at each stage; each stage is finite by the disk-area lower bound. For $y\in K\setminus L$ choose $v$ with $v\cdot y>h_L(v)$ and then a corresponding selected $w$. Now $b=h_K(v)-v\cdot y<s(v)$ and $|w-v|\le3\rho_w$. By (4),
$$
 h_K(w)-w\cdot y
 \le |w-v|^2+b+2|w-v|\sqrt b
 \le (3/4+2)^2s(w) < 8s(w).
$$
So $K\setminus L$ is covered by the caps in the selected directions of heights $8s(w)$. Each cap has volume at most $8\kappa_m(2\sqrt{8})^m s(w)^{1+m/2}$, since its thickness is at most $8s(w)$ and its points are within $2\sqrt{8s(w)}$ of $x(w)$ by (4). Summing and using disjointness of the disks proves (5), since $16(16\sqrt{8})^m\le C_n$.

## 2. A sufficient condition allowing negative curvature in one direction

For a smooth $K$ satisfying (3) put
$$
 H=A_{h_K},\qquad f_K=\det H,\qquad q=f_K^{-1/(n+1)},\qquad p=\frac n{n+1}.
$$
For an arbitrary convex body $L$, denote its surface area measure by $S_L$ and the density of the absolutely continuous part by $f_L$. The standard formula is $\Omega(L)=\int f_L^p\,du$; see [Schneider, formulas (3), (5)](https://home.mathematik.uni-freiburg.de/rschnei/Aff.surf.ell.type.pdf#page=5). Pointwise concavity of the power, $q=f_K^{p-1}>0$ and nonnegativity of the singular part of $S_L$ give
$$
 \Omega(K)-\Omega(L)\ge p\int q\,d(S_K-S_L). \tag{6}
$$

Suppose $A_q+\delta I>0$ for some $\delta>0$, and suppose
$$
 \frac{\det H}{m}\operatorname{tr}\big(H^{-1}(A_q+\delta I)\big)\ge b_0>0
 \quad\text{everywhere}. \tag{7}
$$
We show (1) if $2n C_n\delta<b_0$, with $C_n$ from (5).

Write $T$ for the convex body with support function $q+\delta$. We use mixed volumes $V$ normalized by $V(K[n])=|K|$, repeated arguments in brackets, and the mixed area measure $S$ with
$$
 nV(M,K_1,\ldots,K_m)=\int h_M\,dS(K_1,\ldots,K_m).
$$
We need only symmetry, multilinearity, monotonicity and the area-measure formula for mixed volumes; see [R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Ch. 5](https://www.cambridge.org/core/books/convex-bodies-the-brunnminkowski-theory/400F6173EE613859F144E9598DDD8BDF). In particular $S(T,K[m-1])$ has density equal to the left side of (7): compare the linear term of $S_{K+tT}$ with that of $\det(H+t(A_q+\delta I))$.

By monotonicity and symmetry, keeping just the first replacement of $K$ by $L$,
$$
\begin{aligned}
 \int h_T\,d(S_K-S_L)
 &= n\big(V(T,K[m])-V(T,L[m])\big)\\
 &\ge n\big(V(T,K[m])-V(T,K[m-1],L)\big)\\
 &=\int s\,dS(T,K[m-1])\ge b_0\int s\,du .
\end{aligned}\tag{8}
$$
The price for replacing $q$ by $h_T$ is controlled by the **unweighted** surface area difference. Using $K=\frac12 B+J$ and monotonicity in the repeated slots gives
$$
\begin{aligned}
 \tfrac1{2n}\int 1\,d(S_K-S_L)
 &=\tfrac12\big(V(B,K[m])-V(B,L[m])\big)\\
 &\le V(K,K[m])-V(K,L[m])\le |K|-|L|.
\end{aligned}\tag{9}
$$
Using (9) to bound the subtraction of $\delta\int 1\,d(S_K-S_L)$ from the left side of (8), and using (5) and (6), gives (1) with $c_n=p(b_0-2n C_n\delta)$ when $b_0,\delta$ are chosen in terms of $n$ alone. No smoothness, symmetry, alignment or lower inradius of $L$ was used.

## 3. The examples

Let $t=u_1$, $a=(n+1)(1+\eta)$ and write $h(t)=1+a k^{-4}\cos(kt)$. The identity $\nabla^2_{\mathbb S}t=-t I$ gives
$$
 H=(h-th')I+h''\,dt\otimes dt,\qquad |dt|^2=1-t^2.
$$
Thus $H=I+O(k^{-2})$ and (3) holds for all large $k$. This gives the origin-symmetric body in (2); its boundary is real analytic by the inverse normal parametrization. The support norm assertion follows from differentiating (2) through order three and interpolating the third derivative's $O(k^{-1})$ uniform and $O(1)$ Lipschitz bounds.

Put $r=h-th'$. Then
$$
 f_K=r^{m-1}\big(r+(1-t^2)h''\big),\qquad
 r'= -t h'',\qquad r''=-h''-t h'''.
$$
Uniformly for $-1\le t\le1$ we have $r=1+O(k^{-3})$, $r'=O(k^{-2})$, $r''=O(k^{-1})$, and $h''''=a\cos(kt)$. Consequently
$$
 f_K=1+O(k^{-2}),\quad f_K'=O(k^{-1}),\quad
 f_K''=a(1-t^2)\cos(kt)+O(k^{-1}).
$$
Differentiating $q=f_K^{-1/(n+1)}$ now yields
$$
 A_q=I-(1+\eta)(1-t^2)\cos(kt)\,dt\otimes dt+O(k^{-1}). \tag{10}
$$
At $t=0$ the eigenvalue in the gradient direction of $t$ is $-\eta+O(k^{-1})$. Thus for each fixed $\eta>0$ and all sufficiently large $k$, $q$ is **not** a support function. This proves the failure of elliptic type.

On the other hand the displayed rank-one perturbation in (10) has norm at most $1+\eta$. Take $\eta$ in the advertised range and put $\delta=2\eta$, so $2nC_n\delta\le1/16$. For all sufficiently large $k$ we have $A_q+\delta I>0$. The left side of (7) is bounded below by
$$
 1+2\eta-\frac{1+\eta}{m}+O(k^{-1}),
$$
which is at least $1/4$ for large $k$ since $m\ge2$. Section 2 applies with $b_0=1/4$, proving (1) with $c_n=3p/16$. Finally, for a proper compact convex subset the support gap is positive on a nonempty open set, so the maximum is strict.
