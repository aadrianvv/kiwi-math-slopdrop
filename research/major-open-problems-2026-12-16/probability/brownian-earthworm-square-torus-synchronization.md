# Synchronization in the planar square-torus Brownian earthworm

Research draft, 17 December 2026. Independent proof check passed; external review pending.

**Theorem.** Let \(D\) be the flat square torus of side \(2\) with an open disc of radius \(r\) removed. Two normally reflected Brownian motions on \(\overline D\) driven by the same standard planar Brownian noise synchronize:
\[
 \lim_{t\to\infty}\operatorname{dist}(X_t,Y_t)=0\quad\hbox{almost surely}
\]
for every deterministic pair of starting points, provided \(r>0\) is sufficiently small. This answers [Burdzy–Chen–Pal, Brownian earthworm, Problem 1.3](https://arxiv.org/pdf/1011.5442#page=3) negatively: the three-dimensional non-synchronization theorem has the opposite behavior in this planar geometry. This does not concern the unbounded Euclidean disc exterior, nor claim an exact rate of synchronization. The 2013 paper first appeared as a 2010 preprint.

By Brownian scaling we use the square side \(R=2/r\) with a unit disc removed, denoted \(D_R\). We work at \(R\) large enough for \(R>6\) and for the negative exponent proved in [the companion exponent calculation](brownian-earthworm-square-torus-exponent.md). In that theorem, the regulator-local-time curvature term is \(+1\) and the mean excursion endpoint projection loss is strictly greater than \(1\). We now convert that infinitesimal information to an assertion about every fixed finite-separation coupling.

## 1. Lifts, differentiability, and an upper bound for the flow derivative

Use common lifts to the plane with all open unit discs of centers \(R(\mathbb Z+i\mathbb Z)\) removed. Whenever a lifted path \(\widetilde X\) is on a circle of center \(c\), its inward normal for the allowed region is \(n=\widetilde X-c\). Since \(\widetilde Y\) is outside that same disc, the elementary inequality
\[
 (\widetilde X-\widetilde Y)\cdot n\le\tfrac12|\widetilde X-\widetilde Y|^2
\]
holds without a smallness restriction; the swapped inequality applies at a reflection of \(Y\). The common Brownian noise cancels in the difference. The Stieltjes chain rule and Gronwall give, for all \(s\le t\),
\[
 |\widetilde X_t-\widetilde Y_t|
 \le |\widetilde X_s-\widetilde Y_s|
 \exp\{(L_t^X-L_s^X+L_t^Y-L_s^Y)/2\}.                     \tag{1}
\]
For torus-distance estimates we can start the lifts at a minimizing separation. Later torus distance is at most the indicated lift distance.

We use the following specific ingredients of [Andres, Pathwise Differentiability for SDEs in a Smooth Domain with Reflection, Theorems 2.1 and 2.5, (2.7), (2.10), Lemmas 3.1 and 3.4, Proposition 3.2](https://emis.de/ft/42793). For a normally reflected zero-drift Brownian flow on a bounded smooth plane domain, from a fixed interior starting point \(z\) the fixed-time flow is almost surely directionally differentiable. The derivatives in a direction form a linear right-continuous process with left limits (linearity also follows from the unique linear system in Theorem 2.5). They are constant inside excursions, tangent at the start of a boundary excursion and projected orthogonally onto the new tangent at its end. Local time at a fixed time is continuous in initial position, and the flow is pathwise locally Lipschitz uniformly on bounded time intervals, by Lemma 3.1 and Proposition 3.2. Taking the directional statement on a countable dense set of unit directions, local Lipschitz continuity upgrades it to Fréchet differentiability at each fixed deterministic time: approximate directions by a finite sub-net before taking the difference quotient limit.

These statements apply locally to our periodic lift without any hypothesis on torus topology. Exhaust the periodic domain by bounded smooth domains agreeing in larger and larger central squares, with outer boundary chosen in the empty corridors between cell rows (round the outer corners there). For a fixed base lift and finite interval its path is contained with positive clearance from the artificial boundary of some member of the deterministic exhaustion. The Brownian reflected flow in that member coincides with the original one up to any touch of the artificial boundary, by pathwise uniqueness. Nearby initial points also stay away from it by the bounded-domain continuity, so derivatives and local-time continuity agree on the interval. Countable exhaustion and countably many integration horizons suffice to transfer the right-continuous derivative process; deterministic times on overlapping localized events agree by uniqueness of the derivative and right continuity. Write \(J_t^z\) for this derivative matrix with \(J_0^z=I\).

Pass (1) to directional difference quotients at rational \(s,t\), using continuity of local time in the initial position. Use dense directions and then right continuity. It follows that
\[
 t\longmapsto e^{-L_t^z}\|J_t^z\|
 \quad\hbox{is nonincreasing}.
\]
During an excursion beginning at \(a\) and ending at \(b\), \(J_{b-}^z=J_a^z\) has range in the tangent line at \(X_a\). By the projection at \(b\),
\[
 \|J_b^z\|=|\cos(\arg X_b-\arg X_a)|\,\|J_{b-}^z\|.
\]
Angles refer to the unit circle in the torus, or to the corresponding lift relative to its own lattice center at each endpoint. The equality also holds when the derivative is zero. Combining the exact jumps with the nonincreasing bound is sufficient; we do not need to identify the continuous part of the derivative norm.

Take a smooth bounded nonnegative function \(h(x,y)\) of two boundary points, vanishing near the diagonal, with \(h(x,y)\le-\log|\cos(\arg y-\arg x)|\), whose mean endpoint intensity
\[
 F(x)=\int h(x,y)H_x^R(dy),\qquad
 \bar F=(2\pi)^{-1}\int_{\partial D_R} F\,dS
\]
satisfies \(\bar F>1\). Such a choice follows by monotone convergence from the negative sign theorem: one can multiply an increasing smooth off-diagonal cutoff by \(\tfrac12\log[(1+\epsilon)/(\cos^2(\arg y-\arg x)+\epsilon)]\) and take \(\epsilon\downarrow0\). The function \(F\) is smooth and bounded because the excursion endpoint kernel is smooth off the diagonal. If \(S_t^z\) is the sum of \(h\) over boundary-to-boundary excursions completed by time \(t\), we have proved
\[
 \|J_t^z\|\le \exp(L_t^z-S_t^z).                              \tag{2}
\]
There are only finitely many charged excursions on each compact local-time interval: their intensity is bounded since the cutoff is supported off the diagonal.

## 2. Negative drift of the derivative upper bound

The canonical exit-system formula, with the regulator \(L\), is [Burdzy–Chen–Pal, §2.3, (2.1)–(2.2)](https://arxiv.org/pdf/1011.5442#page=6). In inverse-local-time filtration the sum of excursion marks \(h\) minus \(\int_0^\ell F(X_{\sigma_v})\,dv\) is a martingale with predictable quadratic variation at most \(C\ell\), by the corresponding bounded intensity for \(h^2\). Doob's bound at dyadic \(\ell\) and Borel–Cantelli give \(o(\ell)\) almost surely. At physical time \(t\) the completed excursion sum and the sum up to local-time level \(L_t\) differ by at most one bounded mark.

Here and below positive regulator normalization matters. For any smooth boundary function \(f\), solve the compatible Neumann Poisson problem
\[
 \tfrac12\Delta u=-a_f,\qquad \partial_n u=f,\qquad
 a_f=\frac{1}{2|D_R|}\int_{\partial D_R} f\,dS ,
\]
with inward normal \(n\). Classical Neumann solvability on the smooth compact domain follows from the displayed zero flux compatibility (with outward flux \(-f\)); \(u\) and its gradient are bounded. Itô's formula gives \(\int_0^t f(X_s)\,dL_s=a_ft+u(X_t)-u(X_0)-M_t\), where the martingale has bracket at most a constant times \(t\). In particular \(L_t/t\to a_1=\pi/|D_R|\) almost surely, and \(L_t\) has exponential moments uniformly over all starts at each fixed \(t\), with \(\sup_{t\ge1,z}\mathbb E_z(L_t/t)^2<\infty\). Applying the formula also to \(F\) and substituting \(L_t\) into the local-time martingale gives
\[
 t^{-1}(L_t^z-S_t^z)\longrightarrow
       \lambda:=\frac{\pi}{|D_R|}(1-\bar F)<0                  \tag{3}
\]
for every fixed start \(z\). The bound \((L_t-S_t)^+\le L_t\) provides the uniform square-integrability of its positive part after dividing by \(t\).

## 3. Burn-in makes the small-separation contraction uniform

Consider a block of deterministic length \(1+T\), using the first unit as burn-in. Set \(B=(L_1^X+L_1^Y)/2\). On the independent future Brownian segment write \(W_T^z=L_T^z-S_T^z\) for the upper logarithmic bound (2), and define \(V_T^z=\max(W_T^z/T,-K)\) with \(K>|\lambda|\). Future quantities at \(z=X_1\) refer to evolution restarted there. The conditional density of \(X_1\) given the original starting pair is bounded by a constant \(M\) with respect to area, by the smooth Neumann heat kernel at time \(1\) on a compact domain. By (3) and the uniform square-integrability just noted, \(\mathbb E_z V_T^z\to\lambda\) pointwise, with uniform bound over \(z,T\ge1\) on these expectations. Dominated convergence in area yields
\[
 \sup_{x,y}\left|\mathbb E_{x,y} V_T^{X_1}-\lambda\right|
 \le M\int_{D_R} \left|\mathbb E_z V_T^z-\lambda\right|dz\longrightarrow0 .
\]
Also \(\sup_{x,y}\mathbb E_{x,y}B<\infty\). Choose one sufficiently large \(T\) so that
\(\sup_{x,y}\mathbb E_{x,y}(B+T V_T^{X_1})<0\).
For this fixed \(T\), \(B+T V_T^{X_1}\ge-KT\), and its positive part is bounded by \(B+L_T^{X_1}\); the latter has uniformly bounded exponential moments by the local time estimate and Cauchy–Schwarz, without assuming independence from \(B\). A uniform Taylor estimate for \(e^{p(B+T V_T^{X_1})}\) now gives some \(0<p\le1\) and \(q<1\) such that
\[
 \sup_{x,y}\mathbb E_{x,y}\exp\{p(B+T V_T^{X_1})\}\le q.       \tag{4}
\]

For each fixed interior \(z\), future Fréchet differentiability at time \(T\) implies, for every fixed \(\eta>0\), that the probability of failure of
\[
 \frac{d(X_T^z,X_T^w)}{d(z,w)}\le\|J_T^z\|+\eta
     \quad\hbox{simultaneously for }0<d(z,w)\le u              \tag{5}
\]
tends to zero as \(u\downarrow0\). Measurability follows from pathwise continuity and a countable dense sequence (equivalently use \(0<d(z,w)<u\)); the matrix is obtained measurably by coordinate difference-quotient limits. The fixed-time heat kernel bound at burn-in and dominated convergence in \(z\) make the error probability tend to zero uniformly for the random base \(X_1\) and all initial pairs. For initially near pairs, (1) bounds \(d(X_1,Y_1)\le e^B d(x,y)\), uniformly small in probability as \(d(x,y)\to0\). We can therefore apply (5) with \(w=Y_1\), with uniformly vanishing probability of failure. If the pair already coincides, it remains coincident. On success, (1), (2), and \((a+\eta)^p\le a^p+\eta^p\) give
\[
 \left(\frac{d(X_{1+T},Y_{1+T})}{d(x,y)}\right)^p
 \le \exp\{p(B+TV_T^{X_1})\}+\eta^p e^{pB}.
\]
On failure the ratio still has a uniform \(2p\) moment by (1) and the fixed-time local-time moments. First choose \(\eta\) small, then the allowed initial-distance radius \(\epsilon>0\) small, using Cauchy–Schwarz for this failure contribution. By (4) there are \(q'<1,C<\infty\) such that whenever \(0<d(x,y)\le\epsilon\),
\[
 \mathbb E d(X_{1+T},Y_{1+T})^p\le q'd(x,y)^p,\qquad
 \mathbb E \sup_{s\in[0,1+T]}d(X_s,Y_s)^p\le C d(x,y)^p.       \tag{6}
\]
The second inequality is directly (1).

For starts with distance at most \(\epsilon\), iterate the first inequality at block endpoints until the first exit from distance \(\le\epsilon\) at a block endpoint. The stopped \(p\)-power distance is a nonnegative supermartingale; the exit probability is at most \((d(x,y)/\epsilon)^p\). On the no-exit event the expected alive endpoint \(p\)-power distance decays geometrically. The second inequality in (6) then gives summably small probabilities of any fixed-size fluctuation inside the successive alive blocks. Thus on no exit the full continuous-time distance tends to zero. In particular
\[
 \mathbb P_{x,y}(\text{synchronization})\ge1-(d(x,y)/\epsilon)^p
 \quad (d(x,y)\le\epsilon).                                  \tag{7}
\]

## 4. Every displacement can be brought arbitrarily close

We show that for each \(\delta>0\) the coupled process can reach distance \(<\delta\) with a uniformly positive probability in one unit of time, starting at any pair. It is enough to take \(0<\delta<1/2\). Use deterministic continuous common drivers first. If both starts are on the circle, a direction with positive scalar product with both inward normals leads both into the interior when the normals are not opposite. When they are opposite, a short common tangent segment leads both strictly outside the obstacle, because the obstacle is a round disc. If just one is on the boundary, move slightly in its inward normal direction. Thus we may first bring both to the interior with no reflections, preserving displacement.

Write \(d\) for a shortest displacement vector from \(X\) to \(Y\), so its two coordinates have modulus at most \(R/2\). If \(|d|<\delta/2\), no further motion is needed. Otherwise put \(n=d/|d|\). Keeping this displacement, any common translation of \(X\) along a curve in the complement of the two closed discs centered at \(0\) and \(-d\) moves both particles without reflection. This complement in the torus is path connected: disjoint embedded discs cannot disconnect the torus; if they meet, their union has just the unique intersecting pair of lifts and lies in the embedded ball of radius \(2\) centered at the midpoint of the lifted centers. In this latter ball their union is star-shaped (about an intersection point) and its complement connects to the exterior of the ball. The assertion includes a tangent intersection by the same star-shaped argument.

Translate the interior pair to \(X=(1+\alpha)n\bmod R\), with \(Y=X+d\), for some \(0<\alpha<1/4\); these points avoid both forbidden discs for \(X\). Indeed \(X\) and \(X+d\) lie on the outward radial ray past the circle, and the coordinate bound \(R/2+1+\alpha\) for \(X+d\) keeps it farther than \(1\) from any other lattice center since \(R>6\). Drive inward along \(-n\) first until \(X=n\), then for length \(|d|-\delta/4\). The reflected \(X\) stays at \(n\) in the latter part while \(Y\) moves radially from \((1+|d|)n\) to \((1+\delta/4)n\); throughout it is outside the unit disc and the other lattice copies by the same coordinate estimate. The final torus distance is less than \(\delta\). Periodic copies cause no ambiguity in this explicit part of the trajectory.

Reparametrize the deterministic control to time \(1\), holding where appropriate. Brownian motion has full support on the continuous driving-path space with the supremum norm. Continuity of the normal deterministic Skorokhod solution in this norm and in the initial data on smooth bounded domains is the classical [Lions–Sznitman theorem](https://doi.org/10.1002/cpa.3160370408); here it applies in the plane after the same smooth bounded exhaustion and keeping a margin to its artificial boundary. Thus each starting pair has a neighborhood and a common Brownian tube of positive probability taking all pairs in that neighborhood to distance \(<\delta\) at time \(1\). A finite cover of the compact configuration space gives a uniform positive probability. The Markov property at integer times shows the first such integer entrance is finite almost surely.

Apply (7) at that entrance for any \(0<\delta<\epsilon\), and let \(\delta\downarrow0\). This proves almost-sure synchronization from every fixed pair of starts. No conclusion for the unbounded exterior of one disc follows, because both the compact heat-kernel burn-in and the strict finite-torus exponent were used.
