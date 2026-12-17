# Exact root–critical Wasserstein asymptotics for a radial planar law

Research draft, 17 December 2026. Independent proof and priority review pending.

Let \(\mu\) be a rotationally invariant probability measure on \(\mathbb C\), compactly supported and with bounded planar density, and suppose that density is bounded below by a positive constant almost everywhere on some disk about zero. Let \(X_1,\dots,X_n\) be iid with law \(\mu\), \(P_n(z)=\prod_j(z-X_j)\), and \(Y_1,\dots,Y_{n-1}\) the critical points with multiplicities. Set
\[
  \mu_n=\frac1n\sum_i\delta_{X_i},\qquad
  \nu_n=\frac1{n-1}\sum_j\delta_{Y_j},\qquad
  F(r)=\mu\{z:|z|\le r\}.
\]
**Theorem.** With Euclidean distance in \(W_1\), the following convergence is in probability:
\[
 n\,W_1(\mu_n,\nu_n)\ \longrightarrow\
 \int_0^\infty\frac{r}{F(r)}\,dF(r)+\int_0^\infty r\,dF(r).
\tag{1}
\]
The first term is the microscopic displacement, the second is the cost of normalizing \(n-1\) critical points against \(n\) roots. In particular, for the uniform unit disk the constant is \(2+2/3=8/3\). No assumption of smooth density at the edge of the support or claim for arbitrary laws is made.

O'Rourke–Williams, [*On the local pairing behavior of critical points and roots of random polynomials*](https://arxiv.org/abs/1810.06781), EJP 2020, Theorem 2.3 and Example 2.5, get an upper bound \(O((\log n)^9/n)\) for the unit disk and more general iid laws, and discuss optimality up to logs. Their fixed-root results, and Kabluchko–Seidel [EJP 2019 Theorem 2.2](https://doi.org/10.1214/19-EJP295), identify the first-order inverse-Cauchy-transform displacement for a distinguished root. O'Rourke–Williams [*An asymptotic refinement of the Gauss–Lucas Theorem*](https://arxiv.org/abs/2409.09538) treat outermost radial roots and their joint edge fluctuations, not a bulk Wasserstein constant. Here the simultaneous pairing, small total unpaired-cluster cost, and the transport lower functional are essential beyond a fixed-root approximation. Preliminary comparison found no degree-optimal or exact constant bound covering this radial class.

## 1. Uniform bulk approximation and a local occupancy cap

Put \(m(z)=\int(z-w)^{-1}d\mu(w)\). Bounded area density makes \(m\) continuous, with
\[
 |m(z)-m(z')|\le C|z-z'|\log(e/|z-z'|)
\tag{2}
\]
at distances at most \(1/2\) on a fixed enclosing disk: integrate separately within twice this distance of either kernel pole (cost \(O(|z-z'|)\)) and outside (kernel difference \(O(|z-z'|/|z-w|^2)\)). Angular integration gives \(m(z)=F(|z|)/z\) off zero and \(m(0)=0\), since the circle average of \(1/(z-r e^{it})\) is \(1/z\) for \(r<|z|\) and zero for \(r>|z|\), and the radial law is non-atomic. Bounded density above and below near the origin gives \(F(r)\asymp r^2\) there. Thus on a fixed enclosing disk \(D\) that contains the support with a margin of at least one, \(m\) vanishes only at zero and
\[
 |m(z)|\ge c\,\min(1,|z|)\quad(z\in D),\qquad
 \int |m(z)|^{-1}d\mu(z)=\int_0^\infty r/F(r)\,dF(r)<\infty.
\tag{3}
\]

Write \(r_0=n^{-2/5}\), \(\delta=n^{-11/20}\). Fix a Lipschitz radial cutoff \(\chi\) equal to zero on \([0,1]\), one on \([2,\infty)\), between zero and one elsewhere, and form
\[
 B_n(z)=\sum_{i=1}^n \frac{\chi(|z-X_i|/\delta)}{z-X_i},
\]
defining each summand as zero at its pole. Uniformly on \(D\) the summands are \(O(\delta^{-1})\), are \(O(\delta^{-2})\)-Lipschitz, and have second moments \(O(1+\log(1/\delta))\) by integrating \(1/|z-w|^2\) between \(\delta\) and a bounded diameter. Also \(\sup_D|\mathbb E B_n-nm|=O(n\delta)\). Bernstein on real and imaginary parts at threshold \(n r_0 n^{-1/100}\) gives a failure bound \(O(\exp[-c n^{.04}])\) at each fixed point (the variance contribution has exponent of order \(n^{.18}/\log n\)). Use a deterministic net of mesh \(n^{-3}\) of polynomial size and the Lipschitz bound \(O(n\delta^{-2})\) for \(B_n\) and its expectation. Since \(n\delta=o(nr_0)\), with probability \(1-o(1)\) one has
\[
 \sup_D|B_n-nm|=o(nr_0)
\tag{4}
\]
with deterministic little-oh bound on that event. With probability \(1-o(1)\), every disk of radius \(4\delta\) in \(D\) contains at most a fixed \(K\) roots: compare to a \(\delta\)-mesh grid and disks of radius \(6\delta\) centered there, and use \(\Pr(\#\ge K)\le(C n\delta^2)^K\), where \(n\delta^2=n^{-1/10}\); \(K=40\) is sufficient. Finally the number of roots within \(3r_0\) of zero is \(O(nr_0^2)\) on an event of probability \(1-o(1)\), by the elementary binomial Chernoff bound. In the proof work on these three events, and on distinctness of the roots, which holds almost surely.

## 2. Local matching and the missing center atom

Choose an absolute-for-this-law \(A\) larger than \(16K/c\), where \(c\) is in (3). Write \(s(z)=\max(r_0,\min(1,|z|))\), \(\rho_i=A/(n s(X_i))\), \(R_n=A/(nr_0)\). Let \(U\) be the union of the central disk of radius \(r_0\) and the disks of radii \(\rho_i\) about the roots. We may increase each radius by a factor in \([1,1.1]\) so that no two boundary circles are tangent and no three meet: choose radii successively avoiding the finitely many earlier tangencies and radii through earlier intersections. All centers are distinct almost surely. The finite open circle union has disjoint piecewise-smooth Jordan boundary curves on each component, with the usual negative orientation for hole boundaries: at a two-circle boundary crossing only one corner formed by two arcs remains on the union boundary, and no triple collisions occur.

The graph of intersecting root disks alone has at most \(K\) roots per component. Otherwise the first \(K+1\) centers in a connected traversal all lie within \(2.2K R_n=o(\delta)\) of the first, contradicting the occupancy cap. Hence each such component has diameter \(O(KR_n)=o(r_0)\); for any of its members \(X_i\), the function \(s\) is 1-Lipschitz and at least \(r_0\), so the radii of all its members are comparable to \(\rho_i\). Its diameter is therefore \(O(K\rho_i)\). After adding the central disk the center component is contained in \(\{|z|\le2r_0\}\): every attached root-disk graph component meets the center disk and itself has diameter \(o(r_0)\). The exterior components are unchanged graph components.

Write \(L_n=P_n'/P_n=\sum_i1/(z-X_i)\). Every boundary point of \(U\) is outside the central and all the root disks; thus \(|z|\ge r_0\) and \(|z-X_i|\ge\rho_i\). In the difference \(L_n-B_n\), only roots within \(2\delta\) contribute, at most \(K\). They satisfy \(s(X_i)\le s(z)+2\delta\le2s(z)\). Therefore on all these boundaries, simultaneously,
\[
 |L_n-B_n|\le 2K n s(z)/A,\qquad
 |L_n-nm|< n|m|
\]
by (3)–(4), since \(|m(z)|\ge c s(z)\). The straight-line homotopy preserves boundary winding. The argument principle counts zeros minus poles of \(L_n\) in each component, and its poles are the simple roots there (which cannot be critical points). The winding of \(m(z)=F(|z|)/z\) over the oriented boundary is minus one in the center component and zero in each exterior component, because its positive real factor has zero change of argument and \(1/z\) winds minus the index around zero. The sum of the counts is \(n-1\), so no critical points are left outside these components. Pair roots arbitrarily with criticals within each component, leaving exactly one root \(a_0\) unpaired in the center. In particular \(|a_0|=o(1)\). In the center the matching cost is \(O(nr_0^3)=o(1)\); each exterior root has pair distance \(O(\rho_i)\).

## 3. The microscopic sum tends to the inverse-transform integral

Call an exterior root good if no other root lies within \(4\delta\). Its own exterior component is a singleton disk and has one critical point \(b_i\). On this disk the cutoff term at \(X_i\) is zero and at all other roots it is uncut, since \(\rho_i\le R_n=o(\delta)\). As \(L_n(b_i)=0\),
\[
 b_i-X_i=-1/B_n(b_i)=-(1+o(1))/(n m(X_i)).
\tag{5}
\]
The relative little-oh is uniform over good roots by (4), (2) at distance \(O(R_n)\), and \(|m(X_i)|\ge c r_0\); indeed \(R_n\log(1/R_n)=o(r_0)\). Pair distances at exterior roots that are not good have total \(o_{\mathbb P}(1)\). To see this, \(s(X_i)^{-1}\le (\min(1,|X_i|))^{-1}\), an integrable weight. Conditional on \(X_i\), the no-isolation failure has probability at most \(C n\delta^2=o(1)\) uniformly. The expected sum of \(1/(n s(X_i))\) over exterior failures is therefore \(o(1)\), proving the assertion by Markov. The same integrable-weight argument with \(|m(X_i)|^{-1}\) applies to the good-only truncation of the sum in (5); roots discarded in the center have \(|X_i|\le2r_0\), also negligible by integrability. The law of large numbers thus gives
\[
 \sum_{\rm good}|X_i-b_i|
 = \frac1n\sum_{\rm good}|m(X_i)|^{-1}+o_{\mathbb P}(1)
 \longrightarrow I:=\int |m(z)|^{-1}\,d\mu(z).
\tag{6}
\]
All other pairs have total distance \(o_{\mathbb P}(1)\) by the preceding bound and the central cost. In particular \(\int |z|\,d\nu_n\to \int |z|\,d\mu\) in probability: the paired sums differ in absolute value by at most the total pair cost, and the unmatched root changes the normalized sum by \(o(1)\).

## 4. Sharp transport cost, including normalization

Transport \(1/n\) along each of the \(n-1\) pairs and split the unmatched atom \(a_0\) uniformly among the \(n-1\) critical points. This realizes the prescribed measures and gives
\[
 n W_1(\mu_n,\nu_n)\le
 \sum_{\rm pairs}|X_i-b_i|+\frac1{n-1}\sum_j|a_0-Y_j|
 \longrightarrow I+\int |z|\,d\mu(z)
\]
as an upper bound in probability.

For the reverse inequality, we can enforce near-maximal microscopic pair gains at the same time as the macroscopic optimum. Let \(\varepsilon_n=n^{-1/40}\) and \(f_0(z)=-(1-\varepsilon_n)|z|\). At every good root prescribe \(f_n(X_i)=f_0(X_i)\), and at its partner prescribe \(f_n(b_i)=f_0(X_i)-|X_i-b_i|\). The prescription is 1-Lipschitz within each pair, and the correction from \(f_0\) is at most \(3R_n\) at every prescribed point. Points belonging to different good pairs are at distance at least \(4\delta-2.2R_n\ge2\delta\). The margin \(\varepsilon_n\cdot 2\delta\) in the Lipschitz constant of \(f_0\) dominates \(6R_n\), so all cross-pair Lipschitz inequalities hold. Extend by the McShane formula and clamp between \(f_0-3R_n\) and \(f_0+3R_n\). Maxima and minima of real 1-Lipschitz functions are 1-Lipschitz, and the given nodes remain unchanged. If the good set is empty use \(f_0\). Thus \(f_n\to-|z|\) uniformly on \(D\); no constraint at the unmatched atom is needed.

The exact identity with the two probability normalizations is
\[
 n(\mu_n-\nu_n)(f_n)
  =\sum_{\rm pairs}\bigl(f_n(X_i)-f_n(b_i)\bigr)
       +f_n(a_0)-\nu_n(f_n).
\]
The good pairs give their full distances; the others contribute at least minus their total distance, which is \(o_{\mathbb P}(1)\). The last two terms converge in probability to \(0+\int |z|\,d\mu\). Kantorovich–Rubinstein duality gives the lower bound in (1). Finally for the uniform unit disk \(F(r)=r^2\) on \([0,1]\), so \(I=\int_0^1r^{-1}(2r\,dr)=2\) and \(\int_0^1r(2r\,dr)=2/3\).