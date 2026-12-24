# Entropy of spacelike graphs and nonsymmetric many-body Santaló inequalities

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../review/reports/r317.md)

## Results and scope

Write $\omega_n=|B_2^n|$. A real symmetric $k\times k$ matrix $A=(a_{ij})$ will be called admissible here if it has zero diagonal, nonnegative entries and exactly one positive eigenvalue, counted with multiplicity. Set
$$
q_A(X)=\sum_{i,j}a_{ij}\langle x_i,x_j\rangle,\qquad X=(x_1,\ldots,x_k)\in(\mathbb R^n)^k.
$$

**Theorem 1.** Suppose $K_1,\ldots,K_k$ are bounded measurable sets in $\mathbb R^n$ of positive volume, with respective barycenters $b_i$ and volume radii $r_i=(|K_i|/\omega_n)^{1/n}$. If $A$ is admissible and $q_A(b)\ge0$, then
$$
\boxed{\quad\sup_{x_i\in K_i}q_A(X)\ \ge\ \sum_{i,j}a_{ij}r_i r_j.\quad}
\tag{1}
$$
In particular this holds if all but one of the sets are centered. The constant is sharp, as seen on concentric Euclidean balls at the origin.

For nonsingular $A$, equality for convex bodies requires and suffices that they be origin-centered balls when $k\ge3$, and an origin-centered ellipsoid and a positive multiple of its polar when $k=2$. For bounded measurable sets the same necessity holds up to null sets; one should use essential supremum for a null-set invariant equality statement.

For example, without assuming central symmetry, under $\sum_{i<j}\langle b_i,b_j\rangle\ge0$,
$$
\sum_{i<j}\langle x_i,x_j\rangle\le\binom{k}{2}\quad(x_i\in K_i)
\quad\Longrightarrow\quad
\left(\prod_i r_i\right)^{2/k}
\le\binom{k}{2}^{-1}\sum_{i<j}r_i r_j\le1 .
$$

Two antecedents and the distinction:

* [Chen, Li, Xi and Xu, arXiv:2606.30579, Theorem 1.1 and §§2–4](https://arxiv.org/pdf/2606.30579#page=3) prove the origin-symmetric many-body geometric inequality. We use their idea of viewing a maximizing coupling as a spacelike graph. The elementary-symmetric strengthening for their equal-weight, symmetric case is already implicit in the penultimate inequality of their Lemma 3.1. Their graph bound (1.7) concerns odd contractions. Here the graph need not be odd, and the centering is on a prescribed probability, not on the graph volume. We also allow nonfactorized interaction matrices.
* [Courtade and Wang, arXiv:2509.08998, Corollary 7](https://arxiv.org/pdf/2509.08998#page=5) give a nonsymmetric weighted geometric inequality under an all-scales quadratic inequality between Minkowski gauges and a pair cost. Our hypothesis tests only one Cartesian product. For example, for $k\ge3$, scaled balls of unequal radii can saturate our product-set constraint with equal weights while failing the gauge condition: the normalized vector with all gauges equal to 1 is then not a critical point of the corresponding quadratic Rayleigh quotient.

The main tool below is a sharp entropy bound in indefinite signature. A separate application in §5 concerns the centering necessary in [Kuperberg's Conjecture 5.2](https://arxiv.org/pdf/math/0610904#page=10) on Riemannian volume of spacelike necks.

## 1. An entropy bound on arbitrary spacelike graphs

In $\mathbb R^{d,m}=\mathbb R^d\times\mathbb R^m$ write $Q(x,y)=|x|^2-|y|^2$. A graph $\Gamma=\{(x,f(x)):x\in E\}$ of a 1-Lipschitz map is weakly spacelike. Its induced volume is $J_f(x)\,dx$, where
$$
J_f=\sqrt{\det(I-Df^\top Df)}.
$$
Maps on measurable subsets may be extended by Kirszbraun's theorem. The derivative a.e. on the subset is independent of extension by the density theorem. Given an absolutely continuous random $X$ in $\mathbb R^d$, let $U=(X,f(X))$ and write
$$
h_\Gamma(U)=h(X)+\mathbb E\log J_f(X)
$$
for entropy relative to induced volume; $h$ denotes differential entropy with natural logarithms. A singular base, or positive mass where $J_f=0$, gives entropy $-\infty$.

**Lemma 2.** For finite second moments,
$$
h_\Gamma(U)\le \frac d2\log(2\pi)
 +\frac12\big[\mathbb E Q(U)-Q(\mathbb E U)\big].
\tag{2}
$$
Equality requires $X$ nondegenerate Gaussian, $f(x)=Lx+c$ on its support with $\|L\|<1$, and $\operatorname{Cov}X=(I-L^\top L)^{-1}$. These conditions suffice.

*Proof.* First center $X$ by translation, translating the argument of $f$ accordingly. Start with a density $g$ on a convex body $P$ that is the restriction of a positive smooth function on all of $\mathbb R^d$. By [Berman and Berndtsson, Theorem 1.1](https://arxiv.org/pdf/1207.6128#page=2) there is a smooth convex $\phi$ such that
$$
Z\sim e^{-\phi(z)}\,dz,\qquad X=\nabla\phi(Z),\qquad T=D^2\phi(Z)>0,
$$
with gradient a diffeomorphism onto the interior of $P$. Translate $Z$ to be centered. Change of variables and integration by parts give
$$
\mathbb E\log\det T=h(X)-h(Z),\quad
\mathbb E\operatorname{tr} T=\mathbb E|X|^2,\quad
\mathbb E(X\cdot Z)=d.
\tag{3}
$$
Here $\nabla\phi$ is bounded and $e^{-\phi}$ decays exponentially; the trace identity also follows using increasing cutoff functions and positivity of $T$.

The Brascamp–Lieb variance inequality for $e^{-\phi}$ applied to the components of $f\circ\nabla\phi$ gives
$$
\mathbb E|f(X)-\mathbb E f(X)|^2
\le\mathbb E\operatorname{tr}(Df(X)^\top Df(X)T).
\tag{4}
$$
For clarity, one can first apply the variance inequality on Euclidean balls with the normalized restricted density. The [Neumann Brascamp–Lieb theorem on a convex domain](https://arxiv.org/pdf/1310.2526#page=5) (Theorem 1.2(1), infinite dimensional parameter) gives the same inverse-Hessian bound, and the test functions are locally Lipschitz. Let the balls exhaust space; the right hand integrand is bounded by $\operatorname{tr}T$.

For $S=I-Df^\top Df$,
$$
\log\det S\le\operatorname{tr}(ST)-d-\log\det T
$$
by $\log u\le u-1$ on the eigenvalues of $T^{1/2}ST^{1/2}$. Combining this with (3) and (4) yields
$$
2h_\Gamma(U)\le h(X)+h(Z)-d+\mathbb E Q(U)-Q(\mathbb E U).
\tag{5}
$$
We use [Fathi's sharp symmetrized Talagrand inequality, Theorem 1.1](https://arxiv.org/pdf/1806.06389#page=1), equivalently
$$
h(X)+h(Z)\le d\log(2\pi)+
 \sup_{\text{couplings}}\mathbb E(X\cdot Z)
\tag{6}
$$
when $X$ is centered, with equality only for Gaussians of reciprocal covariance. The gradient coupling above maximizes correlation by convex duality, so its value $d$ proves (2).

To pass to an arbitrary absolutely continuous $X$ we may assume finite entropy, as otherwise the inequality is immediate. Approximate its centered density by centered densities $g_j$ of the preceding kind, converging in total variation, second moments and entropy. Explicitly truncate to balls, cap the density, renormalize, mollify, then mix in a small uniform density on a larger ball containing the smooth support in its interior, and translate to center. Truncation and capping converge by integrability of the second moment and of $g\log g$; at fixed compact support and height bound, mollification and mixing converge in entropy by bounded convergence. Taking diagonal choices gives the stated convergence. Use the same function $f$ on all the approximations. The second moments involving $f$ converge by its Lipschitz bound and uniform integrability. With $f$ replaced by $(1-\epsilon)f$, $\log J$ is bounded, so its integrals converge as well. Letting $\epsilon\downarrow0$ proves the result by monotone convergence.

We include details ensuring rigidity is not lost in this passage. If equality holds, choose approximations $X_j$ and contractions $(1-\epsilon_j)f$ with the left and right sides of (2) converging to their limiting values. By (5)–(6) their centered moment-map partners $Z_j$ satisfy
$$
h(X_j)+h(Z_j)\longrightarrow d\log(2\pi)+d,\qquad
\sup_{\text{couplings}}\mathbb E(X_j\cdot Z_j)=d.
$$
The $Z_j$ have uniformly bounded first moments. Indeed, for some fixed large $R$, the matrices $B_j=\mathbb E[X_j X_j^\top\mathbf1_{\{|X_j|\le R\}}]$ are uniformly positive definite for large $j$. Center $B_j^{-1}X_j\mathbf1_{\{|X_j|\le R\}}$ and call the result $v_j(X_j)$; it is uniformly bounded and $\mathbb E X_j v_j^\top=I$. Center $Z_j/|Z_j|$ similarly, calling it $w_j$. The density $1+\eta v_j\cdot w_j$ against the independent product is a coupling for fixed sufficiently small $\eta>0$. Its correlation is $\eta\mathbb E|Z_j|$, proving the bound.

The laws of $Z_j$ are log-concave. Thus their coordinate tails have uniform exponential bounds: each one-sided survival function is log-concave by Prékopa, is at least $3/4$ at a fixed sufficiently negative point and at most $1/4$ at its opposite. Consequently a subsequence converges in quadratic Wasserstein distance. The supremum in (6) is continuous for this convergence of both marginals by the squared-distance formula. Entropy is upper semicontinuous by lower semicontinuity of relative entropy to the Gaussian and convergence of second moments. Hence the limiting pair attains equality in (6), and $X$ is Gaussian. For such an $X$ repeat (3)–(5) with the linear centered Gaussian gradient coupling, so $T=\operatorname{Cov}X$ is constant. Equality in the Gaussian Poincaré inequality (4) forces $f$ affine, and the matrix tangent inequality forces $S=T^{-1}$. Substitution proves the converse. $\square$

## 2. A two-coordinate lift for the sharp ball constant

**Lemma 3.** Suppose $\Gamma$ is a bounded weakly spacelike graph in $\mathbb R^{d,m}$ and let $U=(X,f(X))$ have any probability law on it satisfying $Q(U)\le1$ almost surely. For $R$ having the usual chi distribution with $d+2$ degrees of freedom, set $c_{d+2}=(\mathbb E R)^2$. Then
$$
h_\Gamma(U)\le \log\omega_d-\frac12 c_{d+2} Q(\mathbb E U).
\tag{7}
$$
In particular, when $Q(\mathbb E U)\ge0$, entropy is at most $\log\omega_d$. Equality at that value forces $U$ to have uniform induced volume on the $Q$-unit ball of a linear spacelike $d$-plane.

*Proof.* Assume the entropy on the left is finite. Thus $X$ has a density and $g=I-Df^\top Df$ is positive definite at almost every sampled point. Put $q(x)=Q(x,f(x))$. At such points,
$$
\frac14\nabla q^\top g^{-1}\nabla q\ \ge\ q.
\tag{8}
$$
Indeed, the left side is the squared $Q$-length of the orthogonal projection of $(x,f(x))$ onto the tangent graph of $Df$, whose orthogonal complement is negative definite. In particular $q=1$ has probability zero since the derivative vanishes almost everywhere on a level set.

Add **two positive coordinates** and for $\theta\in S^1$ define
$$
w(x,\theta)=\big(x,\sqrt{1-q(x)}\,\theta;\ f(x)\big).
$$
Use the extended quadratic form, still denoted by $Q$. These points have $Q(w)=1$ and nonnegative squared differences. The full cone of their positive multiples is still a weakly spacelike graph: for $r,s>0$,
$$
Q(rw-sw')=(r-s)^2+rsQ(w-w')\ge0.
$$
This gives both injectivity of projection onto the positive coordinates and a 1-Lipschitz graph map. The parametrization is injective where $q<1$, since $Q$ recovers the radius.

For the lifted angular surface, the angular direction in the circle has squared length $1-q$, is orthogonal to the base derivatives, and their Gram matrix is $g+\nabla q\,\nabla q^\top/[4(1-q)]$. Thus the induced angular volume is
$$
J_f(x)\,\Lambda(x)\,dx\,d\theta,\qquad
\Lambda=\sqrt{1-q+\tfrac14\nabla q^\top g^{-1}\nabla q}\ \ge1 .
$$
The radial direction is unit and orthogonal to all angular directions. Cone volume therefore has the additional factor $r^{d+1}\,dr$.

Take the original law of $X$, an independent uniform $\Theta$ on $S^1$ and independent $R$ as in the statement. **No Jacobian reweighting is made in this probability law.** For $Y=Rw(X,\Theta)$,
$$
\mathbb E Q(Y)=d+2,\qquad
Q(\mathbb E Y)=c_{d+2}Q(\mathbb E U),
$$
whereas the Jacobian enters the entropy:
$$
h_{\rm cone}(Y)=h_\Gamma(U)+\mathbb E\log\Lambda+\log(2\pi)
 +h(R)+(d+1)\mathbb E\log R.
\tag{9}
$$
These change-of-variables assertions apply without smoothness. Restrict to countably many charts with $1-q$ bounded away from zero and $r$ in compact subintervals of $(0,\infty)$. There the parametrization is Lipschitz, with positive induced Gram determinant at the sampled points almost surely, hence also full-rank positive-coordinate projection. The area formula gives absolute continuity of the projected law and the stated density formula. The entropy identity is well-defined: the negative part of the logarithm of the inverse induced density is integrable by the right side of (9) with $\log\Lambda$ omitted, and the positive part is controlled by finite second moment and the fact that induced density of volume relative to projected Lebesgue measure is at most 1 (compare with a Gaussian reference density).

Apply (2) to this cone graph and subtract the radial entropy in (9). The standard Gaussian polar-coordinate formula gives
$$
\frac{d+2}{2}\log(2\pi e)
=h(R)+(d+1)\mathbb E\log R+\log|S^{d+1}|,
\qquad \frac{|S^{d+1}|}{2\pi}=\omega_d.
$$
This proves (7).

For equality when $Q(\mathbb E U)\ge0$ we must have $Q(\mathbb E U)=0$ and equality in (2). The lifted graph on the full support of the nondegenerate projected Gaussian is an affine spacelike plane. It passes through zero since the law of $Y$ has zero in its support. The law is invariant under rotations of the added coordinates, hence the graph map is independent of them. The mean is null in a spacelike plane and is therefore zero. By Lemma 2, $Y$ is the standard Gaussian in the induced Euclidean metric on that plane. Its angular part is uniform on the sphere, and projecting away the two extra coordinates gives the uniform unit-ball law (equivalently, use the angular Jacobian above for a linear graph). This proves the claimed rigidity. $\square$

## 3. The quadratic coupling and its tangent inequality

First suppose $A$ nonsingular. Thus $q_A$ is isometric by a linear map to signature $(n,n(k-1))$. Use the uniform marginal probabilities on the sets $K_i$ and a coupling $\pi$ maximizing the mean of $q_A$. The supports can be taken compact; they are contained in the closures of the sets. By ordinary multimarginal Kantorovich duality there are convex potentials $\phi_i$ with
$$
\sum_i\phi_i(x_i)\ge q_A(X),\qquad
\text{equality on }\operatorname{supp}\pi.
\tag{10}
$$
Here the majorization may be taken on a product of closed balls with the supports strictly inside. Indeed on these compact domains cost transforms successively replace each potential by the supremum of the cost minus the other potentials over their variables. This keeps feasibility and cannot increase the dual objective. They are uniformly Lipschitz and convex in their own variables since the diagonal vanishes. After normalizing additive constants, compactness gives attainment; continuity gives the stated contact on the support.

For two support points $X,Y$, swap the $i$th coordinates and apply (10) to the resulting two tuples. This gives
$$
\sum_j a_{ij}\langle x_i-y_i,x_j-y_j\rangle\ge0.
$$
Summing yields $q_A(X-Y)\ge0$. In the isometric coordinates the support therefore forms a weakly spacelike graph over its positive projection $p\in E\subset\mathbb R^n$. In the original coordinates denote the inverse parametrization by $F(p)=(W_1(p),\ldots,W_k(p))$; it is Lipschitz. The projected law has a density $h(p)$ because a null set has null image under $W_i$, and the $i$th marginal is absolutely continuous. At almost every sampled point put $M_i=DW_i(p)$ and stack these vertically into $M$. By the area formula,
$$
|\det M_i|\ \ge\ |K_i|h(p).
\tag{11}
$$
Indeed, the probability of any measurable subset of $E$ is at most the $i$th marginal mass of its image, bounded by the image volume divided by $|K_i|$.

The induced metric in the parameter $p$ is
$$
G=M^\top(A\otimes I_n)M\ge0.
$$
We claim the pointwise estimate
$$
(\det G)^{1/n}\ \ge\ \sum_{i,j}a_{ij}|\det M_i\det M_j|^{1/n}.
\tag{12}
$$
This does not require the $M_i$ to be symmetric. By Aleksandrov twice differentiability and the absolutely continuous marginals, almost surely (10) at $X=F(p)$ has a second-order expansion with positive semidefinite difference Hessian
$$
H=\operatorname{diag}(D^2\phi_i(x_i))-2A\otimes I_n.
$$
Moreover $HM=0$: the difference has zero first derivative and vanishes on the graph. At density points of $E$ with $F$ differentiable, approach in each coordinate direction by points of $E$ with increments $t e_j+o(t)$. The second-order expansion gives $(Me_j)^\top H(Me_j)=0$, which implies the claim by positivity.

For any matrix $L$ of determinant 1 set $R_i=(M_i LL^\top M_i^\top)^{1/2}$ and stack the $R_i$ into $R_*$. Compare $\operatorname{tr}(R_*^\top H R_*)\ge0$ with $\operatorname{tr}((ML)^\top H ML)=0$. The block-diagonal terms cancel. Thus
$$
\operatorname{tr}(L^\top G L)\ge\sum_{i,j}a_{ij}\operatorname{tr}(R_iR_j)
\ge n\sum_{i,j}a_{ij}|\det M_i\det M_j|^{1/n},
$$
using trace versus determinant on $R_i^{1/2}R_jR_i^{1/2}$. The infimum of the left side over such $L$ is $n(\det G)^{1/n}$, including the singular case by approximation. This proves (12).

## 4. Proof of Theorem 1

Let $S$ be the essential supremum of $q_A$ on the product. By continuity this bounds the cost on the product of marginal supports. It is positive: the independent product has mean $q_A(b)\ge0$ and the nonconstant quadratic cannot be constant on a set of positive Lebesgue measure. Normalize $S=1$ by scaling all sets. In the graph coordinates, (11)–(12) give
$$
\sqrt{\det G}\ge h(p)\left(\sum_{i,j}a_{ij}|K_i|^{1/n}|K_j|^{1/n}\right)^{n/2}.
$$
Hence the graph entropy of the **coupling probability** satisfies
$$
\frac n2\log\left(\sum_{i,j}a_{ij}|K_i|^{1/n}|K_j|^{1/n}\right)
\le \int h(p)\log\frac{\sqrt{\det G(p)}}{h(p)}\,dp
\le \log\omega_n-\tfrac12 c_{n+2} q_A(b).
\tag{13}
$$
The last inequality is (7), since the mean of the coupling in the original coordinates is exactly the tuple of marginal barycenters. This proves (1); no centering of the induced graph volume is asserted.

If $A$ is singular, discard any isolated zero rows and corresponding columns. The remaining nonnegative matrix is irreducible since two nontrivial components would have two positive eigenvalues. Take a positive unit top eigenvector $v$. The matrices
$$
A_\epsilon=A+\epsilon(vv^\top-\operatorname{diag}(v_i^2))
$$
are nonsingular admissible for $\epsilon>0$: the quadratic form is negative definite on $v^\perp$ and positive on $v$. Although $q_{A_\epsilon}(b)$ need not be nonnegative, the proof of (13) applies with its correction term whenever the essential supremum is positive. These suprema converge to $S>0$ by boundedness. Normalize each separately and pass to the limit to obtain (1).

Suppose now that $A$ is nonsingular and equality holds, still with $S=1$. Then (13) and Lemma 3 force the coupling to be the uniform law on a linear spacelike unit ball. Write $X_i=L_i Z$ with $Z$ uniform on $B_2^n$ and
$$
\sum_{i,j}a_{ij}L_i^\top L_j=I_n .
$$
The $L_i$ are nonsingular by the marginals, and $K_i=L_i B_2^n$ up to null sets. In this isometric parametrization the trace comparison of §3 with $L=I$ must be an equality: the trace is $n$ and the determinant lower bound is $n$ by the equality of the radii expression. Thus for every positive edge $ij$, $(L_iL_i^\top)^{1/2}(L_jL_j^\top)^{1/2}$ is a scalar matrix, by equality in the trace–determinant inequality.

Every pair of distinct indices is a positive edge: otherwise the corresponding independent coordinate vectors are mutually orthogonal null vectors for a nondegenerate form of signature $(1,k-1)$, which is impossible. For $k\ge3$ the scalar-product condition around each triangle forces every positive square root to be scalar, so the sets are balls. For $k=2$ it gives precisely reciprocal ellipsoids up to scale. Convex bodies agreeing a.e. agree exactly, and the stated examples attain equality by direct evaluation.

## 5. Spacelike necks: what centering buys

[Kuperberg, *From the Mahler conjecture to Gauss linking integrals*, §2](https://arxiv.org/pdf/math/0610904#page=4) defines a spacelike neck in $H^+=\{Q=1\}\subset\mathbb R^{d,m}$ as a spacelike section over the sphere; [Conjecture 5.2](https://arxiv.org/pdf/math/0610904#page=10) asks about maximal Riemannian volume. Here we use exactly the section formulation of the arXiv text. Write $\sigma_{d-1}=|S^{d-1}|$, and let $b_N$ denote the barycenter of **normalized induced Riemannian volume** on a smooth spacelike neck $N$.

**Corollary 4.** For $d\ge2$,
$$
\log\frac{\operatorname{Vol}N}{\sigma_{d-1}}\le
 -\frac{c_d}{2}Q(b_N),\qquad c_d=(\mathbb E\chi_d)^2 .
$$
Thus among necks with $Q(b_N)\ge0$, in particular among necks of zero barycenter, the maximum occurs precisely on the intersections with linear spacelike $d$-planes.

In contrast, with no centering and $m\ge1$ there is no finite maximum: $N_t=\{(\sqrt{1+t^2}\,u,t e):u\in S^{d-1}\}$, where $e$ is a fixed negative-coordinate unit vector, has volume $\sigma_{d-1}(1+t^2)^{(d-1)/2}$. These are sections, and are isotopic through sections to $N_0$. This elementary observation is separate from the centered inequality. The antipodal upper bound alone also follows from the odd graph inequality in [Chen et al., (1.7)](https://arxiv.org/pdf/2606.30579#page=4) applied to a truncated cone.

*Proof.* The positive cone on $N$ is a graph over the positive coordinates by the section property: each positive ray meets the projected section once. Its tangent is spacelike because the radial vector has $Q$-length 1 on $N$ and is orthogonal to the tangent of $N$. The homogeneous graph map is smooth away from $0$ and has derivative norm uniformly below 1 by compactness, hence is Lipschitz with that bound also across $0$. For independent uniform induced-volume $\xi$ on $N$ and $R\sim\chi_d$, take $Y=R\xi$. Then $Q(Y)=R^2$, $\mathbb E Y=(\mathbb E R)b_N$, and induced cone volume is $r^{d-1}\,dr\,d\operatorname{Vol}_N$. Apply (2), subtracting the standard radial entropy as before. Equality at the centered maximum forces the full cone to be a linear spacelike plane by Lemma 2; conversely such planes give the round metric. $\square$
