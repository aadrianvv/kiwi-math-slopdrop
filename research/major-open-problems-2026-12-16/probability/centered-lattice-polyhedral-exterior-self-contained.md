# The centered bounded lattice tail in a polyhedral exterior

Research support note, December 18, 2026. This verifies the only potentially delicate nonsmooth input to the drifted polyhedral first-entry theorem without treating the interior estimates in [Denisov–Wachtel (2015), Remark 4](https://arxiv.org/pdf/1110.1254#page=7) as automatic at a corner. That remark already states the bounded-jump starlike conclusion; this note is a direct specialized justification, not a priority claim on the centered tail. Its useful mechanism is that the Taylor-defect summability is governed by a codimension-two skeleton, not by a global smooth boundary estimate.

Let \(C\subset\mathbb R^h\) be a proper closed full-dimensional convex polyhedral cone, let \(K=\mathbb R^h\setminus C\), and let \(X\) have independent identically distributed bounded centered increments on a full-rank lattice with positive definite covariance. Assume span one on its increment lattice (in the sense of the usual lattice local limit bound), and assume every start under consideration can be moved along some sequence of surviving points asymptotic to an interior ray of \(K\). In the drifted application this follows from the guarded unit-step path before projection. Whiten the marginal covariance first; nonsingular linear maps preserve the lattice and polyhedral assumptions. Write \(\tau=\inf\{n\ge1:X_n\in C\}\), \(u\) for the positive \(p\)-homogeneous Brownian Dirichlet function on \(K\), and \(\kappa\) for the corresponding Brownian survival constant.

**Claim.** There is a positive killed-walk harmonic function \(V\) at every such start, with
\[
 \Pr_x(\tau>n)\sim\kappa V(x)n^{-p/2}.
\]
Recording the endpoint in \(\sqrt n B\) for a fixed compact interior set \(B\) of positive limiting measure and null boundary changes the prefactor by precisely its limiting Brownian meander mass. There is also the bound \(q_n(x)=\Pr_x(\tau>n)\le C(1+|x|)^p n^{-p/2}\) at all starts. A half-space is the usual one-dimensional theorem. Below assume \(C\) is not a half-space, so in particular \(h\ge2\). Boundary faces may be nonsimple or have lineality.

## 1. Brownian corner bounds and bounded-shift corrector

Use a nonredundant intersection of half-spaces \(C=\bigcap_i\{\ell_i\ge0\}\). Fix \(w\in-\operatorname{int}C\) with \(\ell_i(w)<0\) for all \(i\). The exterior \(K\) is a Lipschitz graph domain in direction \(-w\), hence simply connected and regular for the Dirichlet problem; its spherical section is also connected. Uniform inward movement holds:
\[
 d(y+t w)\ge c(d(y)+t)\quad(t\ge0,\ y\in K),\qquad d(y)=\operatorname{dist}(y,C). \tag{1}
\]
Indeed \(d(y)\) is comparable to \(\max_i(-\ell_i(y))_+\): one direction follows from distance to each containing half-space, the other by moving along \(-w\) until all inequalities hold. Thus (1) also implies the uniform translation-inside condition. The angular domain strictly enlarges a hemisphere, so its first Dirichlet eigenvalue is strictly below that of the hemisphere and \(0<p<1\). Strictness follows by extending the hemisphere ground state by zero, since a minimizer on the larger connected domain must be positive throughout.

We use the Brownian fixed-start and uniform small-start kernel asymptotics from [Bañuelos–Smits, Theorem 1 and Lemma 5](https://www.math.purdue.edu/~banuelos/Papers/cones.pdf), as written in [Denisov–Wachtel, Lemma 18, equations (30)–(32)](https://arxiv.org/pdf/1110.1254#page=26). They apply here: the generating domain is regular, and the cone is Lipschitz and simply connected as needed for the angular comparison in Lemma 5. To sharpen the all-location bound (30) for this particular exterior, choose a nearest point \(b\in C\) to \(y\). Since \(b+C\subset C\), survival starting at \(y\) is bounded by survival in \(K\) starting at \(y-b\). Consequently
\[
 \Pr_y^{\rm BM}(\tau_K>t)\le C d(y)^p t^{-p/2},
 \qquad u(y)\le C d(y)^p . \tag{2}
\]
The second follows from the first by taking the Brownian asymptotic. Only convexity and the additive cone structure are used here, not smoothness.

Write \(S\) for the union of all intersections \(H_i\cap H_j\) of two distinct facet hyperplanes. Any two such normals are independent, since neither positive proportionality (redundancy) nor negative proportionality (no full-dimensional interior) is possible. Thus \(S\) is a finite union of linear subspaces of codimension two. Put \(s(y)=\operatorname{dist}(y,S)\).

Choose \(M\) fixed so \(K+Mw\) is more than twice the maximum jump size away from \(C\). Define \(v(y)=u(y+Mw)\) for \(y\in K\) and for those immediate jump endpoints from \(K\), and define arbitrary zero values elsewhere. Then
\[
 f(y)=E[v(y+\xi)-v(y)],\quad y\in K,\qquad
 |f(y)|\le C(1+\max\{d(y),s(y)\})^{p-3}. \tag{3}
\]
For \(d(y)\) at least a fixed fraction of \(s(y)\), and both not bounded, apply the interior third-derivative estimate on a ball of radius \(c d(y)\) around the shifted point. Its harmonic function values are \(O(d(y)^p)\) by (2). The centered first-order term vanishes and the isotropic second-order term vanishes by harmonicity. For \(d(y)\ll s(y)\), choose the nearest boundary point \(b\). It is in the relative interior of a single facet, since otherwise \(s(y)\le|y-b|\). No other hyperplane meets a ball of radius \(c s(y)\) about \(b\): for any fixed pair the distance to their intersection is at most a constant times the maximum of the distances to the individual planes. There are only finitely many pairs; choose the small ratio uniformly. Inside this ball the boundary is one plane, and \(u\) extends across it by odd harmonic reflection. By (2) its reflected supremum is \(O(s(y)^p)\). A smaller concentric ball contains the shift and all jump points if \(s(y)\) is large, so the same Taylor argument gives \(O(s(y)^{p-3})\). If both distances are bounded, the fixed interior shift and (2) give uniform boundedness, completing (3). At an exit the unshifted point lies within the largest jump size of \(K\), so \(v(X_\tau)\) is uniformly bounded by (2).

## 2. Uniform summability and positivity

Use the iid bounded-vector case of [Zaitsev's multidimensional strong approximation, Theorem 1.3](https://numdam.org/item/PS_1998__2__41_0.pdf#page=3). For any prescribed \(A\), the walk and Brownian motion can be coupled on a horizon \(n\) with maximum discrepancy \(O_A(\log(2+n))\) off an event of probability \(O(n^{-A})\), also for the step interpolation by Gaussian unit-interval maxima. Translating by \(O_A(\log(2+n))w\) on this coupling and using (1)–(2) gives
\[
 q_n(y),\ \widehat q_n(y)
 \le C n^{-p/2}(1+d(y)+\log(2+n))^p,\qquad y\in K, \tag{4}
\]
where the hat denotes reversed increments. The coupling error is absorbed by increasing \(A\); all bounds remain uniform in \(y\).

Split the killed kernel into three blocks of comparable integer lengths, and bound the free middle block by its full-rank lattice local-limit upper bound \(Cn^{-h/2}\). Summing over the ends of the middle block gives
\[
 p_n^K(x,y)\le C n^{-h/2}q_{\lfloor n/3\rfloor}(x)
                                      \widehat q_{\lfloor n/3\rfloor}(y).
\]
This uses reversal only for the last block, not reversibility. Combining (3)–(4), its product with \(|f(y)|\) is bounded by
\[
 C n^{-h/2-p/2}\log(2+n)^p
       (1+s(y))^{2p-3}
\]
uniformly in \(x\), where \(q(x)\le1\) and \(2p-3<0\) were used. In any ball of radius \(R\ge2\), on any translate of the fixed full-rank lattice, the number of points within \(t\le R\) of \(S\) is \(O(R^{h-2}(t+1)^2)\). This follows by disjoint small balls at the lattice points and the elementary tube-volume bound, uniformly in the center of the large ball. Dyadic summation, including \(s>R\) by the total ball count, bounds the sum of the displayed spatial weight by
\[
 C R^{h-2}\max(1,R^{2p-1})\log(2+R).
\]
Take \(R=\sqrt n\log(2+n)\) centered at \(x\). The complement probability for the free bounded-increment walk is superpolynomially small, by the coordinate Hoeffding bound. Since \(f\) is bounded there as well, this gives
\[
 \sup_x E_x[|f(X_n)|;\tau>n]
  \le C n^{-1-\min(p,1-p)/2}(\log(2+n))^{C'},
\]
with the exponent interpreted in the usual way at \(p=1/2\), where the extra logarithm is harmless. This is summable for \(0<p<1\).

Telescoping the bounded-time stopped drift gives
\[
 V(x):=\lim_{n\to\infty}E_x[v(X_n);\tau>n]
 =v(x)+E_x\sum_{j<\tau}f(X_j)-E_x[v(X_\tau)] .
\]
The sum converges absolutely and uniformly in the start; \(\tau<\infty\) almost surely by (4) for fixed \(x\). The overshoot term is uniformly bounded. In particular \(V\ge0\) and \(|V(x)-v(x)|\le C\) everywhere. Harmonicity follows from first-step decomposition and passage to the finite-support limit. Along any interior ray and bounded (or sublinear) perturbations of it, \(v\to\infty\), so \(V>0\) there eventually. The surviving finite path to arbitrarily deep points along such a ray then gives \(V(x)>0\) for every claimed start by harmonicity.

## 3. From the corrector to exact tails

Choose \(\epsilon>0\) sufficiently small. Let \(\nu_n\) be the first time before killing at which \(d(X_{\nu_n})\ge n^{1/2-\epsilon}\), or \(+\infty\) if there is none. At every large-\(n\) block of length \(\lfloor n^{1-2\epsilon}\rfloor\), the free increment has uniformly positive probability to be in a fixed ball times \(n^{1/2-\epsilon}\) along \(w\), chosen so the block endpoint is deep from every exterior start by (1). On this event the walk either was killed or has reached deep interior. The central limit theorem and independent successive block increments therefore give
\[
 \Pr_x(\tau>N_n,\nu_n>N_n)\le \exp(-c n^\epsilon),
 \qquad N_n=\lfloor n^{1-\epsilon}\rfloor .
\]
A maximal bounded-increment concentration bound makes the event \(\max_{k\le N_n}|X_k|> n^{1/2-\epsilon/4}\) exponentially small in a positive power of \(n\) for every fixed \(x\). Polynomial weights of the positions up to that bounded horizon do not change either conclusion.

Consider a landing point \(y\) in the remaining range \(d(y)\ge n^{1/2-\epsilon}\), \(|y|\le n^{1/2-\epsilon/4}\). Positive harmonic interior gradient estimates give \(u(y+\Delta)=u(y)(1+O(|\Delta|/d(y)))\) for \(|\Delta|\le d(y)/4\). Also there is a polynomial lower bound
\[
 u(y)\ge c |y|^p (d(y)/|y|)^b
\]
for a fixed \(b>0\). Follow \(y+t w\) up to \(A|y|\) for a fixed large \(A\) and use a chain of \(O(1+\log(|y|/d(y)))\) overlapping interior balls whose radii grow geometrically, by (1). The last point divided by \(|y|\) ranges in a compact interior set. This proves the lower bound by Harnack. Taking \(\epsilon\) small, it yields \(u(y)\ge c n^{p/2-(p+b)\epsilon}\to\infty\) throughout the landing range. Therefore \(V(y)=u(y)(1+o(1))\), by the bounded corrector and the fixed inward shift.

Now compare lattice survival from \(y\), for remaining horizon \(t=n-k\) with \(k\le N_n\), with Brownian survival from \(y\pm C\log(2+n)w\) using the strong approximation and (1) in the two directions. Both Brownian starts are inside the cone. Their survival asymptotics are uniform on this range by equations (31)–(32) above, the bounded change of \(u\) relative to itself follows from the gradient estimate, and the coupling error \(n^{-A}\) is negligible by the polynomial lower bound. The same comparison with endpoints uses slightly enlarged and shrunken sets by \(O(\log n/\sqrt n)\); a compact interior set with null boundary follows from the uniform small-start Brownian density. Thus \(q_{n-k}(y)\sim\kappa n^{-p/2}V(y)\) uniformly on the indicated range, also with the specified endpoint factor.

Optional stopping of the killed harmonic function at \(\nu_n\wedge N_n\) shows \(E_x[V(X_{\nu_n});\nu_n\le N_n,\tau>\nu_n]\to V(x)\) because the no-entrance term is negligible. Discarding the exponentially rare oversized landings likewise has negligible effect. Markov at \(\nu_n\) and the uniform comparison prove the fixed-start claims including the endpoint factor. Finally, choose a fixed point \(x_*\) with \(V(x_*)>0\), and a compact ball \(B\) about a sufficiently deep point of the direction \(w\) with \(\ell_i(z)\le-\|\ell_i\|\) for all \(z\in B\). After \(\lfloor R^2\rfloor\) steps there is surviving mass at least \(cR^{-p}\) in \(RB\) by the endpoint law, and survival from every landing point there dominates survival from every point of norm at most \(R\), by using identical increments. Apply the fixed-start upper bound at time \(n+\lfloor R^2\rfloor\) and take \(R\) comparable to \(1+|y|\). This proves the final uniform polynomial bound used by the cutoff argument.
