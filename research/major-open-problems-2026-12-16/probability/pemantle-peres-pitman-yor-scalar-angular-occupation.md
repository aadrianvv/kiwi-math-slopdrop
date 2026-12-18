# A scalar Brownian angular occupation determines its joint radial occupation

**Theorem.** Let \(W\) be standard Brownian motion in \(\mathbb R^d\), \(d\ge2\), started at zero and run for unit time. Fix a unit vector \(e\), put \(R_t=|W_t|\), \(\Theta_t=W_t/R_t\) for \(t>0\), and \(X_t=\langle e,\Theta_t\rangle\). From the single probability measure \(\int_0^1\delta_{X_t}\,dt\) on \([-1,1]\), one can recover, by a Borel map almost surely, the joint occupation \(\int_0^1\delta_{(R_t^2,X_t)}\,dt\). Equivalently one recovers the occupation in the two coordinates \((\langle e,W_t\rangle,|W_t-\langle e,W_t\rangle e|)\). This does not recover the missing orientation in \(e^\perp\).

This is a scalar compression companion to the planar angular theorem. A targeted search for radial recovery from one scalar angular occupation did not locate a predecessor. With the **entire** angular measure as input, one also gets a direct all-dimensional reconstruction of the entire spatial occupation by applying the theorem to countably many \(e\), as described below. For \(d\ge3\) that entire-angular implication is already a consequence of [Pemantle–Peres–Pitman–Yor, Theorem 1.2](https://arxiv.org/pdf/math/0404097#page=4) and the classical exact Hausdorff measure of the Brownian trace; see [Ciesielski–Taylor (1962), §5, Theorem 5 for every \(d\ge3\)](https://doi.org/10.1090/S0002-9947-1962-0143257-8) and [Mörters–Peres, p. 189](https://www.mi.uni-koeln.de/~moerters/book/book.pdf#page=198) for the occupation-measure formulation, which also credits Ray and Taylor for \(d=2\). The new assertion here is the one-scalar input, not the high-dimensional complete-angular implication or recovery of path order.

## 1. Recovering weighted marginals

Planar Brownian motion does not return to zero after time zero (apply the logarithmic annulus hitting formula after each positive rational time); higher dimensions follow by two-coordinate projection. The radial martingale \(U=\int\Theta\cdot dW\) and the tangential martingale \(V=\int(e-X\Theta)\cdot dW\) satisfy \(d\langle U\rangle=dt\), \(d\langle V\rangle=(1-X^2)dt\) and \(d\langle U,V\rangle=0\). The supremum of \(R\) on \([0,1]\) has all positive moments.

For \(p\in\{0,2,4,\ldots\}\) put \(\mu_p(A)=\int_0^1R_t^p{\bf1}_{\{X_t\in A\}}dt\), and let \(\nu_p(dx)=(1-x^2)\mu_p(dx)\). At a fixed interior dyadic angle-coordinate \(a\in(-1,1)\), set \(h_a(x)=|x-a|\) and smooth it by a nonnegative, even, compactly supported approximate identity of scale \(\epsilon\), writing \(h_{a,\epsilon}\). On \(r>0\), the polar Laplacian of \(r^{p+2}h(x)\), with \(x=\langle e,w/|w|\rangle\), is
\[
 r^p\left((p+2)(p+d)h(x)+(1-x^2)h''(x)-(d-1)xh'(x)\right).
\]
Indeed on the unit sphere \(\nabla_S x=e-x\Theta\) and \(\Delta_S x=-(d-1)x\). The radial derivative is \((p+2)r^{p+1}h\); the angular martingale term is \(r^{p+1}h'\,dV\). Apply Itô's formula first after a positive time and let that time go to zero, using the \(R\) moments and the initial factor \(R^{p+2}\to0\). Since \(h''_{a,\epsilon}=2\rho_\epsilon(\cdot-a)\), it follows that \((\rho_\epsilon*\nu_p)(a)\) equals
\[
 \begin{split}
 &R_1^{p+2}h_{a,\epsilon}(X_1)
 -(p+2)\int_0^1 R^{p+1} h_{a,\epsilon}(X)\,dU
 -\int_0^1 R^{p+1} h'_{a,\epsilon}(X)\,dV\\
 &\quad-\frac{(p+2)(p+d)}2\int_0^1 R^p h_{a,\epsilon}(X)\,dt
 +\frac{d-1}{2}\int_0^1 R^p X h'_{a,\epsilon}(X)\,dt .
 \end{split}
 \tag{1}
\]
Write \(F_p(a)\) for the right side without smoothing, taking any value for the derivative at its jump. At deterministic positive times, \(R_t\) is independent of \(\Theta_t\), which is uniform. The law of \(X_t\) has a density proportional to \((1-x^2)^{(d-3)/2}\), locally bounded in \((-1,1)\); this follows by slicing the sphere or normalizing a Gaussian. Thus \(\mathbb P(|X_t-a|\le\epsilon)=O_a(\epsilon)\) for fixed interior \(a\). The derivative error in (1) is bounded and supported in that event; the error for \(h\) is \(O(\epsilon)\) uniformly. Itô isometry for the martingales and Cauchy–Schwarz for the time integrals show \(\mathbb E|(\rho_\epsilon*\nu_p)(a)-F_p(a)|^2=O_{p,a,d}(\epsilon)\). The evaluations \(F_p(a)\) at all interior dyadics are therefore recoverable from \(\mu_p\) by almost sure limits along \(\epsilon=2^{-n}\).

## 2. The observable mixed variation

Partition any half-open interval \(A=[a,b)\) with dyadic endpoints strictly within \((-1,1)\) into consecutive shrinking dyadic cells \(I_i=[a_i,a_{i+1})\). The density just used implies zero time occupation at all deterministic cell endpoints, almost surely. Since \(h'_{a_{i+1}}(x)-h'_{a_i}(x)=-2{\bf1}_{I_i}(x)\) away from them, (1) gives
\[
 F_p(a_{i+1})-F_p(a_i)=2M_i^p(1)+E_i^p,\qquad
 M_i^p(s)=\int_0^s R^{p+1}{\bf1}_{I_i}(X)\,dV .
 \tag{2}
\]
Terms involving \(h\) contribute \(O_p(|I_i|^2)\) to each mean-square error since \(h\) is Lipschitz in \(a\). The extra drift term involving the jump is bounded by \(C_d\int_0^1R^p{\bf1}_{I_i}(X)\,dt\); the sum of the expected squares of these terms tends to zero. In fact, for any \(u\ge0\),
\[
 \sum_i\mathbb E\left(\int_0^1R_t^u{\bf1}_{I_i}(X_t)\,dt\right)^2\longrightarrow0 .
 \tag{3}
\]
In the double time integral for the left side, being in the same shrinking cell forces equality in the limit. At distinct deterministic positive times, conditional on the earlier \(W\), the later \(W\) has a Gaussian density, and a fixed level set of \(w\mapsto\langle e,w/|w|\rangle\) (including the two poles) has Lebesgue measure zero. So equality has probability zero. The dominating expectation of \(\sup R^{2u}\) is finite. This proves (3), hence \(\sum_i\mathbb E|E_i^p|^2\to0\).

For clarity, the principal terms in (2) need no assertion of a semimartingale in the spatial variable. In chronological time,
\(\sum_i\langle M_i^p,M_i^q\rangle_1=\nu_{p+q+2}(A)\).
By (3) at \(u=2p+2\) and the fourth-moment martingale maximal inequality,
\(\mathbb E\max_i\sup_{s\le1}|M_i^p(s)|^4\to0\); the individual brackets are bounded by the integrals in (3) at this exponent. Itô's product identity expresses \(\sum_i M_i^p(1)M_i^q(1)-\nu_{p+q+2}(A)\) as one martingale integral against \(V\); at each time, at most one cell contributes. Its squared \(L^2\) bound is at most twice the sum of
\(\mathbb E[\max_i\sup_s|M_i^p(s)|^2\int_0^1 R_t^{2q+2}\,dt]\)
and the term with \(p,q\) swapped, because \(d\langle V\rangle\le dt\). Both vanish by Cauchy–Schwarz. Finally \(\sum_i\mathbb E|M_i^p(1)|^2\) is bounded, so the \(E_i^p\) terms vanish from the spatial mixed sums by Cauchy–Schwarz. Therefore
\[
 \sum_i [F_p(a_{i+1})-F_p(a_i)][F_q(a_{i+1})-F_q(a_i)]
 \ \longrightarrow\ 4\nu_{p+q+2}(A)
 \quad\text{in probability}. \tag{4}
\]

## 3. Reconstruction and limitation

Replace limits in probability by deterministic subsequential almost sure limits simultaneously for the countably many tests (use a diagonal subsequence with summable exceptional probabilities). Start with known \(\mu_0\) and successively use \((p,q)=(0,2n)\) in (4). The interior dyadic intervals determine \(\nu_{2n+2}\) on \((-1,1)\); then divide by \(1-x^2\) there. The poles have zero chronological occupation almost surely by Fubini, so this recovers \(\mu_{2n+2}\) on all of \([-1,1]\). These are Borel rules: evaluate on the countable family of intervals and invert its Borel injective code for finite measures by the Lusin–Souslin theorem, with an arbitrary default outside the image; division uses monotone truncations of a nonnegative Borel density.

Now the known \(\mu_{2n}(A)\) are the radial moments of \(R^2\) restricted to every scalar-coordinate interval \(A\). The squared radial path is bounded on \([0,1]\), so polynomials determine each radial measure on a compact radial interval. Two candidate joint measures have a common finite radial bound, hence agree on all rectangles and coincide. This inverse is Borel again, by the countable code on the standard Borel space of candidate probability measures having some integer radial bound and no mass at \(x=\pm1\). This proves the theorem.

For the optional complete-angular statement, use the same rules on \(\langle e,\Theta\rangle\) for each \(e\) in a countable dense set of unit vectors. They recover the \(\langle e,\cdot\rangle\)-projections of each weighted measure \(\int R_t^{2n}\delta_{\Theta_t}\,dt\) on the sphere. The Fourier transforms on those lines determine the measure by continuity and uniqueness, hence give a countable Borel code (use rational frequencies along the lines). Then the same radial moment argument on sphere–radius rectangles recovers full spatial occupation.

Finally a reflection fixing \(e\) and reversing a vector \(v\perp e\) leaves the observed scalar occupation unchanged pathwise. If it recovered the original spatial occupation, the latter would almost surely equal its reflected image by invariance of Wiener measure. This is impossible: the first moment in direction \(v\) is a nondegenerate centered Gaussian \(\int_0^1\langle v,W_t\rangle dt\), which changes sign under reflection. Thus the scope of the one-coordinate result cannot be widened to the missing spatial orientation.
