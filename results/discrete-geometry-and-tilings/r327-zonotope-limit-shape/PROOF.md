# Limit shape of lattice zonotopes in an arbitrary convex body

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r327.md).

## 1. Statement

Let $K$ be a compact convex body with nonempty interior in $\mathbb R^d$, $d\ge2$, and let $\mathcal F(K,n)$ be the set of convex zonotopes contained in $K$ with vertices in $n^{-1}\mathbb Z^d$. Count the actual subsets of $K$, not equivalence classes or ordered generating lists. Write $h_K$ for the support function. All logarithms are natural.

**Theorem.** There is a unique limit shape $K_0\subseteq K$, a full-dimensional translated zonoid. For every $\epsilon>0$ there is $c_\epsilon>0$ such that, for all sufficiently large $n$,
$$
\boxed{\displaystyle
\frac{\#\{P\in\mathcal F(K,n):d_H(P,K_0)>\epsilon\}}
{\#\mathcal F(K,n)}
\le \exp(-c_\epsilon n^{d/(d+1)}).}
\tag{1}
$$
This holds with or without the restriction to full-dimensional zonotopes. The shape and logarithmic count are determined by a convex minimization problem below.

This answers [Bárány, Bureaux and Lund, *Convex cones, integral zonotopes, limit shape*, §6, Question 2](https://arxiv.org/pdf/1610.06400#page=17) in their $1/n$ mesh and Hausdorff-distance normalization. They discuss dimension two and prove the cube case in Theorem 6.2. Their geometric-generator method is a starting point here. The fixed cube also has much finer enumeration results, including [Buffière](https://arxiv.org/abs/2106.01005) and [Bodini–Buffière](https://arxiv.org/abs/2610.39900). We address arbitrary convex containers and do not claim a relative counting asymptotic. Question 1 about unrestricted polytopes is separate.

Set
$$
a_d=\frac1{2\zeta(d)},\quad F(t)=-\log(1-e^{-t})\ (t>0),\quad F(0)=+\infty .
$$
For a finite nonnegative Borel measure $\sigma$ on the unit sphere call it balanced if $\int u\,d\sigma(u)=0$. Define
$$
g_\sigma(x)=\frac12\int |u\cdot x|\,d\sigma(u),\qquad
\Phi(g)=a_d\int_{\mathbb R^d} F(g(x))\,dx.
$$
Then
$$
\boxed{\displaystyle
\lim_{n\to\infty} n^{-d/(d+1)}\log\#\mathcal F(K,n)
=\min_{\sigma\ {\rm balanced}}
\left(\int h_K\,d\sigma+\Phi(g_\sigma)\right).}
\tag{2}
$$
For any minimizing measure, put $g=g_\sigma$. The shape in (1) is the unique translate inside $K$ of the centered zonoid $Z$ with support function
$$
h_Z(u)=a_d\int_{\mathbb R^d}
          \frac{|u\cdot x|/2}{e^{g(x)}-1}\,dx.
\tag{3}
$$

## 2. Attainment, contact, and uniqueness of position

Fix $x_*\in\operatorname{int}K$ and $r>0$ with $x_*+r B\subseteq K$, where $B$ is the Euclidean unit ball. On balanced measures the first term in (2) is at least $r\|\sigma\|$, with $\|\sigma\|$ the mass. A balanced measure supported on the signed coordinate axes with equal positive masses gives finite objective, since then $g_\sigma$ is a norm, $F(g_\sigma)$ is at worst logarithmically singular at zero and decays exponentially at infinity. A minimizing sequence therefore has bounded mass on a compact space. A weakly convergent subsequence has balanced limit, its $g_\sigma$ converge pointwise, and Fatou's lemma gives attainment.

The support of every minimizer spans $\mathbb R^d$. Otherwise $g_\sigma$ is constant along a nonzero direction and $\Phi(g_\sigma)=+\infty$, by integration along that direction. Thus $g$ is a norm. Moreover $g$ itself is unique because $F$ is strictly convex on $(0,\infty)$ and two different continuous norms differ on a positive-measure set. The measure need not be unique.

Formula (3) defines a finite, even, sublinear, continuous function, positive on all nonzero directions, hence the support function of a centered full-dimensional convex body. It is a zonoid: the integral is a limit of nonnegative finite sums of support functions of centered segments, uniformly on the unit sphere. To see the uniform approximation, truncate the tails using integrability of $|x|/(e^{g(x)}-1)$ and approximate the angular measure of the remaining segments by a fine finite partition.

For every balanced nonnegative $\beta$, first variation along $\sigma+t\beta$, $t\ge0$, yields
$$
\int(h_K-h_Z)\,d\beta\ge0 .
\tag{4}
$$
Indeed $F'(q)=-(e^q-1)^{-1}$ and $g_\beta(x)=O_\beta(|x|)$, so an integrable majorant for the derivative is a constant times $|x|/(e^{g(x)}-1)$. Fubini gives (3). Varying the positive scale of $\sigma$ in both directions shows
$$
\int(h_K-h_Z)\,d\sigma=0.
\tag{5}
$$
For negative scale increments near zero use the same majorant with $g/2$.

We justify that (4) gives an actual feasible translation. Minimize over $b\in\mathbb R^d$ the continuous coercive function
$$
m(b)=\max_{|u|=1}\big(h_Z(u)+b\cdot u-h_K(u)\big).
$$
At a minimizer, zero is in the convex hull of the active directions. Otherwise strict separation gives a vector with strictly negative scalar product on that compact active set, hence on a neighborhood of it. A small step in this vector decreases the maximum, using the strict gap on the compact complement. Take a balanced probability measure supported on the active set. Integrating the active equality and using (4) shows $m(b)\le0$, so $Z+b\subseteq K$.

For **every** feasible translation $b$, the nonnegative continuous slack $h_K-h_Z-b\cdot u$ integrates to zero against $\sigma$ by (5) and balance. It must therefore vanish everywhere on $\operatorname{supp}\sigma$. Any two feasible translations have difference perpendicular to this entire support, so are equal by spanning. Write $b_0$ for the unique feasible translation and $K_0=Z+b_0$. This argument works without any symmetry or smoothness of $K$.

## 3. Primitive generators and a product measure

Let $\mathcal V$ consist of one of each pair of opposite primitive integer vectors, choosing the one with first nonzero coordinate positive. A lattice zonotope has, up to translation, a unique description by a finitely supported family of integers $k_v\ge0$, $v\in\mathcal V$, with centered form
$$
Z_k=\sum_{v\in\mathcal V}[-k_v v/(2n),k_v v/(2n)] .
$$
Indeed aggregate parallel segments. For each direction a functional perpendicular to it and not perpendicular to any other generator exposes a translate of that entire aggregate segment. Its endpoints are lattice vertices, so its directed difference is $k_v v/n$. Conversely every such list gives a lattice zonotope by using the segments $[0,k_vv/n]$. A permissible center is precisely a point of the coset
$$
\sum_v k_v v/(2n)+n^{-1}\mathbb Z^d,
\tag{6}
$$
before imposing containment. In fact the uncentered sum has lattice vertices, and any translation preserving lattice vertices is a lattice vector. A center of a contained zonotope belongs to $K$, so each list has at most $O_K(n^d)$ permissible placements inside $K$.

Put $R=n^{1/(d+1)}$. For a continuous even positively homogeneous function $f$ of degree one set
$$
S_k(f)=n^{-1}\sum_v k_v f(v),\qquad
\psi_u(x)=|u\cdot x|/2 .
$$
Thus $S_k(\psi_u)=h_{Z_k}(u)$. If $Z_k+b\subseteq K$, then, using balance,
$$
S_k(g)=\int h_{Z_k}\,d\sigma\le A,\qquad A=\int h_K\,d\sigma.
\tag{7}
$$

For any continuous even positively homogeneous $f$ comparable to Euclidean length with positive bounds, the partition function over all lists is
$$
\mathcal Z_R(f)=\sum_k e^{-R^d S_k(f)}
=\prod_{v\in\mathcal V}(1-e^{-f(v/R)})^{-1}.
$$
We have
$$
R^{-d}\log\mathcal Z_R(f)\longrightarrow \Phi(f).
\tag{8}
$$
For a continuous compactly supported test away from zero, the primitive lattice sum divided by $R^d$ on all primitive vectors converges to $1/\zeta(d)$ times its integral. Indeed, apply Möbius inversion for common divisors and use the Riemann sum at each fixed divisor $j$; the contribution in absolute value after normalization is bounded by $C j^{-d}$ since there are $O((R/j)^d)$ relevant nonzero vectors whenever the count is nonzero. Even functions give half this on $\mathcal V$. Apply this to cutoffs of $F(f)$, removing them by domination. For instance the normalized sum over $0<|v|<\epsilon R$ is $O(\epsilon^d(1+|\log\epsilon|))$ for small $\epsilon$, by dyadic annuli, the logarithmic bound and the lattice point count in a ball. The normalized tail at $|v|>M R$ tends uniformly to zero as $M\to\infty$ by exponential decay. This proves (8); the product for each fixed $R$ converges to a finite value and its expansion is justified by monotonicity.

Use the probability on finite lists proportional to $e^{-R^dS_k(f)}$, denoted by $\mathbb P_f$. Equivalently it uses independent geometric multiplicities. For any continuous even positively homogeneous $\psi$ as above, not necessarily positive, sufficiently small $|t|$ leave $f-t\psi$ comparable to Euclidean length. By (8),
$$
R^{-d}\log\mathbb E_f\exp(tR^d S_k(\psi))
\longrightarrow\Phi(f-t\psi)-\Phi(f).
$$
The derivative of the limit at zero is
$$
M_f(\psi)=a_d\int_{\mathbb R^d}\frac{\psi(x)}{e^{f(x)}-1}\,dx
$$
by the same dominated differentiation as before. Therefore for each $\gamma>0$,
$$
\mathbb P_f\{|S_k(\psi)-M_f(\psi)|>\gamma\}
\le e^{-cR^d}
\tag{9}
$$
for a suitable positive $c$ and all sufficiently large $n$. This follows by the exponential Markov inequality first at a sufficiently small positive $t$ and then at a negative one.

Taking $f=g$ gives $M_g(\psi_u)=h_Z(u)$ and $M_g(g)=A$ by (5). More generally, if $f=\lambda g$ with $\lambda>0$, substitution gives
$$
M_f(\psi_u)=\lambda^{-d-1}h_Z(u),\qquad
M_f(f)=\lambda^{-d}A,\qquad
\Phi(f)=\lambda^{-d}\Phi(g).
\tag{10}
$$
The concentration of the support functions in (9) is uniform on the sphere at every fixed accuracy, still with exponentially small failure probability. Indeed apply it first to the $d$ coordinate directions to bound the radius of $Z_k$ by a fixed constant except with such a probability. The support functions are then uniformly Lipschitz, so a fixed fine net suffices.

## 4. Counting and conditioning

Denote $J=A+\Phi(g)$. By (6), (7) the count of contained zonotopes is at most
$$
O_K(n^d)\,e^{R^d A}\mathcal Z_R(g).
\tag{11}
$$
For a lower bound take $\lambda>1$, $f=\lambda g$, and $b_\lambda=\lambda^{-d-1} b_0+(1-\lambda^{-d-1})x_*$. The body $\lambda^{-d-1}Z+b_\lambda$ has a uniform positive margin in $K$: it can be enlarged by the ball of radius $(1-\lambda^{-d-1})r$ and still lies in $K$ by convexity. By (9), (10) and the uniform support estimate, with probability tending to one the centered configuration is arbitrarily close to $\lambda^{-d-1}Z$, is full-dimensional, and satisfies
$$
S_k(f)\ge\lambda^{-d}A-\gamma .
$$
Here closeness is at a sufficiently small fixed tolerance; full dimension follows from the positive inradius of the centered limiting body. Each such list fits inside $K$ by taking a center within $O_d(1/n)$ of $b_\lambda$ from its own coset (6). Distinct lists yield distinct zonotopes. The number of these lists is at least
$$
(1-o(1))\,\mathcal Z_R(f)\exp\big(R^d(\lambda^{-d}A-\gamma)\big).
$$
Taking normalized logs and then $\gamma\downarrow0$, $\lambda\downarrow1$ gives the lower rate $J$, proving (2).

Finally, for every $\epsilon>0$ there is $\gamma>0$ such that a placement $Z_k+b\subseteq K$ at Hausdorff distance greater than $\epsilon$ from $K_0$ must have $d_H(Z_k,Z)\ge\gamma$. Otherwise a sequence of centers in compact $K$ would have a subsequential limit $b$ with $Z+b\subseteq K$ and $d_H(Z+b,K_0)\ge\epsilon$, contradicting the uniqueness proved in §2. By uniform support concentration at $f=g$, this bad event costs an exponential factor $e^{-cR^d}$ in (11). The denominator is $\exp((J+o(1))R^d)$ by (2), even restricting to full dimension. This gives (1).

## 5. Normalization check: the cube

For $K=[-1,1]^d$, place equal masses $t$ at each of $\pm e_j$, so $g(x)=t\|x\|_1$. Choose $t^{d+1}=2^{d-2}\zeta(d+1)/\zeta(d)$. Formula (3), by expanding $(e^g-1)^{-1}$ and integrating, gives $h_Z(e_j)=1$ for every $j$. Thus $Z\subseteq K$ and there is equality at all the indicated contacts. These conditions suffice for optimality: by convexity, the directional derivative of the objective toward any other balanced measure $\beta$ is $\int(h_K-h_Z)\,d(\beta-\sigma)\ge0$. The center is zero. Homogeneity in (3) gives
$$
h_Z(u)=\frac12\int_{\{x:\|x\|_1\le T\}} |u\cdot x|\,dx,\qquad
T^{d+1}=(d+1)!\,2^{1-d}.
$$
Indeed the integral of $|u\cdot x|e^{-jt\|x\|_1}$ is $(d+1)!(jt)^{-d-1}$ times its integral over the unit cross-polytope. This matches the limiting zonoid of [Bárány–Bureaux–Lund, Theorem 6.2](https://arxiv.org/pdf/1610.06400#page=18), including the factor $1/2$.

## Reviewed companion from the December campaign

PROOF-RECORD upgrade only R327, not new theorem entry: main 571eec0 R327 already states exact same shape, exponential concentration and variational logarithmic count. Explicit C_d angular integral in this draft equals main radial functional by polar integration. Independent proof audit of alternate manuscript passes: balanced measures bounded mass+Fatou, positive g_* because Lipschitz zero would create divergent inverse power, strict convexity unique g. Active budget and Farkas finite subsystem yield center; spanning active normals and balance unique center, quantitative center control. Primitive merged segments unique lattice multiset; common halfspace representatives give vertex at zero and center coset; polynomial translation multiplicity. Primitive sum Mobius inversion summable j^-d and log-series ell^-(d+1), exact constant. Geometric mgf perturbation differentiates support, fixed net gives exponential concentration. Counting upper via Gibbs budget, lower via shrunk zonoid strict feasibility and nearest lattice center; equal leading entropy, exponential quotient; Legendre optimum density and affine determinant scaling. Primary Bárány–Bureaux–Lund 2018 Q2 and cube/fixed endpoint prior; targeted fresh search no exact external arbitrary-container result. Existing R327 draft can be independently reviewed with this proof of record, not another ranked close. See [barany-bureaux-lund-zonotope-arbitrary-body](supporting/barany-bureaux-lund-zonotope-arbitrary-body.md).
