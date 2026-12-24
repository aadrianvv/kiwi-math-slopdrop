# Symmetry cannot be dropped from the Khoshnevisan–Xiao time-capacity comparison

[Khoshnevisan–Xiao, *Additive Lévy Processes: Capacity and Hausdorff Dimension* (2004), §3, Theorem 3.6 and Problem 3.10](https://www.stt.msu.edu/~xiaoyimi/Germany.pdf#page=7) ask whether symmetry and absolute continuity can be dropped from their comparison of time-set hitting with the capacity for \(\Phi(s)=p_{|s|}(0)\) (absolute values in all parameter coordinates). The literal comparison fails upon dropping **symmetry alone**, even for one parameter, in one spatial dimension, with centered finite-variance increments and everywhere strictly positive smooth transition densities satisfying their Fourier \(L^1\) assumption. Thus the counterexample does not depend on how to interpret the gauge when no density exists or on how to sign incomparable coordinate increments. It does not rule out different kernels or answer the unrestricted space-time Problem 3.11.

**Counterexample.** There is an explicit real centered bounded-variation Lévy process \(X\) and a deterministic compact middle-thirds Cantor set \(E\subset[1,2]\) such that, for every \(a\in\mathbb R\),
\[
 \mathcal C_{\Phi}(E)>0,\qquad
 \inf_{t\in E}p_t(a)>0,\qquad
 \mathbb P\{a\in X(E)\}=0,\qquad \Phi(s)=p_{|s|}(0).
 \tag{1}
\]
There is also a two-parameter example with both clocks genuinely varying along a full antidiagonal interval instead of a Cantor set.

A general exact point-hitting rule explains the obstruction. For independent scalar bounded-variation Lévy processes \(X_j(t)=b_j t+U_j(t)\), with \(U_j\) pure jump, let \(Y(v)=\sum_j X_j(\gamma_j(v))\) for componentwise monotone Lipschitz \(\gamma:[r,s]\to(0,\infty)^N\). Choose \(u_j<\min\gamma_j\) with \(u_j>0\), and assume the independent anchor \(\sum_j X_j(u_j)\) has a Lebesgue density positive almost everywhere. Then for each fixed compact \(A\subset[r,s]\) and level \(a\),
\[
 \mathbb P\{\exists v\in A:Y(v)=a\}>0
 \quad\Longleftrightarrow\quad
 \int_A\left|\sum_j b_j\gamma_j'(v)\right|\,dv>0 .
 \tag{2}
\]
Here \(b_j\) is the uncompensated finite-variation drift, not the mean increment; signs of the clock derivatives in (2) are essential.

## 1. A pathwise image criterion after removing jump atoms

Let \(f=g+h\) on a bounded interval, where \(g\) is Lipschitz and \(h\) is an absolutely summable series of signed step jumps, either left- or right-continuous at their thresholds. The thresholds form a countable set \(D\). We claim
\[
 |f(A)|>0 \quad\Longleftrightarrow\quad \int_A |g'(v)|\,dv>0
 \tag{3}
\]
for a compact \(A\) (image measure is Lebesgue; the image of the compact by the Borel map is analytic, hence Lebesgue measurable).

For the upper implication when the integral is zero, \(f(A\cap D)\) is countable. Discard a finite set of largest jumps so that the summed absolute sizes of all remaining jumps are at most \(\varepsilon\), and denote the discarded thresholds by \(D_\varepsilon\subset D\). Cover \(A\setminus D\) by an open set \(O\) disjoint from \(D_\varepsilon\) and with \(\int_O |g'|<\varepsilon\), using outer regularity of the finite measure \(|g'|dv\) and then intersecting with the complement of the finite threshold set. On each component interval \(I\) of \(O\) the discarded step functions are constant and
\[
 {\rm diam}\, f(I)\le \int_I |g'(v)|dv+
            \sum_{\text{remaining thresholds in }I}|\Delta h|.
\]
Intersect with the original parameter interval, treating its endpoints as a finite set if necessary. The component intervals are disjoint, so the sum of these bounds is at most \(2\varepsilon\). This proves the claimed null image, in particular the Lusin null-set property of \(f\). The argument allows either convention at each jump; no left-limit value has been silently filled in.

Conversely, an absolutely summable pure-jump path has derivative zero Lebesgue-a.e. This follows, for example, by dominating differences on an interval by its atomic total-variation measure and using the Lebesgue differentiation theorem for that singular measure. Thus \(f'=g'\) a.e. If the integral in (3) is positive, a positive-measure subset of \(A\setminus D\) consists of differentiability points with \(|f'|\ge\kappa>0\) for some \(\kappa\). Further partition by a radius \(1/m\) on which the error from the tangent line is at most \((\kappa/2)|w-v|\), and by subintervals of diameter less than \(1/m\). These countably many sets cover those differentiability points and one has positive measure (the tangent-error conditions are universally measurable; equivalently approximate away from the countable thresholds by rational tests and include the threshold points themselves). For two points \(v,w\) in that subset, differentiation at \(v\) gives \(|f(w)-f(v)|\ge(\kappa/2)|w-v|\). The inverse on that subset's image is Lipschitz, forcing the latter to have positive outer measure. This proves (3).

For the claimed curve, subtract the anchor at \((u_j)\). Since bounded-variation Lévy jumps on each compact interval have almost surely summable absolute size, the composition of its jump part with any monotone continuous clock is still a summable series of step functions: each spatial jump threshold is crossed at most once in the direction of that clock, and a plateau at a threshold only chooses the appropriate one-sided convention. The continuous part is the Lipschitz function \(g(v)=\sum_j b_j\gamma_j(v)\). Independent increments make the anchor independent of the whole function after its subtraction. Conditional on the remaining sample paths, hitting \(a\) somewhere on \(A\) is the event that the anchor is in \(a-f(A)\), which has positive probability if and only if this image has positive Lebesgue measure. Apply (3), giving the deterministic criterion (2). The hitting event and image sections are analytic from joint Borel evaluation, so conditioning/integration works in the completed probability spaces. No independence of values at differing curve times is used.

## 2. Centered smooth process and positive wrong capacity

Let \(S\) be the exponentially tempered positive \(1/2\)-stable subordinator:
\[
 \mathbb E e^{-z S_t}=\exp[-t((1+z)^{1/2}-1)],\qquad z\ge0.
\]
Writing \(q_t(x)=\dfrac{t}{2\sqrt\pi}x^{-3/2}e^{-t^2/(4x)}{\bf1}_{x>0}\) for the untempered subordinator density, its density is \(e^{t-x}q_t(x)\) (verify by Laplace transform). Let \(G_t\) be independent rate-one compound Poisson with standard Gaussian marks, and set
\[
 X_t=S_t-\tfrac12 t+G_t.
\]
The continuous drift in the bounded-variation representation is \(-1/2\); the subordinator mean is \(t/2\), so \(X\) is centered with finite variance. It is not symmetric. For every \(t>0\) the single-Gaussian-jump component guarantees strict positivity of the transition density at every real location. Its characteristic function is integrable with all polynomial weights, since \(\Re(1-i\xi)^{1/2}\ge c|\xi|^{1/2}\) at large \(|\xi|\); this also gives smooth densities and joint continuity away from \(t=0\) by Fourier domination. In particular it satisfies the literal absolute continuity assumption of Theorem 3.6.

At the origin, the no-Gaussian-jump term is \(e^{-t}e^{t-t/2}q_t(t/2)\). The density contribution from one or more Gaussian jumps is \(O(t)\), because each conditional Gaussian convolution has a uniformly bounded density and the event has probability \(O(t)\). Therefore
\[
 p_t(0)=e^{-t/2} q_t(t/2)+O(t)
       \sim \sqrt{2/\pi}\,t^{-1/2}\qquad(t\downarrow0).
 \tag{4}
\]
Put the standard middle-thirds Cantor set in \([1,2]\), and use its equal cylinder measure. Its interval mass is \(O(\ell^{\log 2/\log 3})\) on intervals of length \(\ell\), so its \(|v-w|^{-1/2}\) energy is finite by integration of the mass bound over distances. The kernel \(\Phi(v-w)\) has this upper singularity by (4) and is bounded on distances in any compact interval away from zero. Hence the same measure has finite \(\Phi\)-energy and \(\mathcal C_\Phi(E)>0\). Also \(p_t(a)\) is continuous and positive on \(t\in E\) for every fixed \(a\), so the explicit lower-bound factor \(\inf_{t\in E}p_t(a)\) in Theorem 3.6 does not vanish. Finally apply (2) with the identity clock, anchor time \(1/2\), and \(|E|=0\), proving polarity and (1). In one parameter the density of an oriented increment at zero is the same in both time directions, so putting the direction sign into the density-at-zero gauge alone would not remedy this example.

For the additional two-parameter example take two iid copies of this \(X\) and \(\gamma(v)=(2+v,3-v)\) on \(0\le v\le1\). Their continuous drifts on the curve cancel, so the whole parameter interval is polar for every fixed level by (2). But the kernel in the original comparison along the curve is that of \(X_1(h)+X_2(h)\) at zero, with \(h=|v-w|\); its law is \(X(2h)\), so (4) gives finite energy of uniform parameter measure. Every site on the curve has the same strictly positive density at any given level, since the total time is \(5\). Thus the failure also occurs on a full nontrivial interval with two moving clocks, without a thin Cantor target. This last example explains why signed time directions can matter independently of the one-parameter failure.

**Priority and scope.** The 2004 original asks the question explicitly for Theorem 3.6 and the gauge in (3.3). Searches under its numbered problem, nonsymmetric additive Lévy level-set capacities and finite-variation/drift counterexamples found general related Lévy sharp-hitting results but no presentation of this obstruction under the original smooth positive density condition. The demonstration uses elementary bounded-variation image theory and a familiar tempered density, not a new general space-time potential theory. It excludes the original comparison without symmetry, not other correctly adapted capacity formulations.

[Related nonsymmetric spatial-range theory](https://arxiv.org/abs/0706.4164) concerns the capacity of a spatial target added to the whole-parameter range. That setting is distinct from the original time-set kernel on a prescribed parameter set considered here.
