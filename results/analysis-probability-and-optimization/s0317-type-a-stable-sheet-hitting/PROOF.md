# Hitting probabilities for type-A stable sheets: Khoshnevisan–Xiao Conjecture 3.12

[Khoshnevisan–Xiao, *Additive Lévy Processes: Capacity and Hausdorff Dimension* (2004), Conjecture 3.12, §3 p.160](https://www.stt.msu.edu/~xiaoyimi/Germany.pdf#page=8) ask for their Corollary 3.4 to hold for type-A stable sheets, replacing the additive process by the genuine independently scattered Lévy sheet. The conjecture holds, with the usual positive-time quadrant (the zero-coordinate boundary of a sheet is deterministically zero). The proof gives actual intersections, not intersections with a range closure.

Let \(S(t)=M(\prod_{j=1}^N[0,t_j])\) in \(\mathbb R^d\), where \(M\) is an independently scattered strictly \(\alpha\)-stable random measure with Lebesgue control, \(0<\alpha\le2\). Nondegeneracy and type A are as in [Ehm (1981), *Sample function properties of multi-parameter stable processes*, (A1)–(A3), (0.3)–(0.6)](https://link.springer.com/content/pdf/10.1007/BF00535741.pdf#page=4): the stable law is not supported in a halfspace, the exponent is homogeneous (including the specified strict Cauchy case), and \(\Re\Psi(\xi)\asymp|\xi|^\alpha\). For Borel \(F\subset\mathbb R^d\) the following are equivalent:
\[
 {\rm Cap}_{d-N\alpha}(F)>0,\qquad
 \mathbb P\big(|F+S((0,\infty)^N)|>0\big)>0,\qquad
 \mathbb P\big(F\cap S((0,\infty)^N)\ne\varnothing\big)>0 .
 \tag{1}
\]
Here \(|\cdot|\) is \(d\)-dimensional Lebesgue measure. For definiteness the capacity is the Bessel energy with Fourier weight \((1+|\xi|^2)^{-N\alpha/2}\); on compact sets its positivity agrees with the Riesz capacity of index \(d-N\alpha>0\), logarithmic capacity at \(d=N\alpha\), and is automatic for nonempty targets when \(d<N\alpha\). Taking the positive quadrant is necessary for the \(F=\{0\}\) interpretation in the subcritical/critical case; axes only add the obvious deterministic hit of zero.

Old results include Ehm's point results and supercritical surjectivity (Theorem 6.1), [Khoshnevisan–Shi (1999), Corollary 6.2](https://www.math.utah.edu/~davar/PPT/ARCHIVES/bscap.pdf) for Brownian sheets, and [Khoshnevisan–Nualart (2008), Theorem 5.1 and Corollary 5.2](https://www.upf.edu/documents/7239875/7240410/Khoshnevisan_2008.pdf#page=18) for deterministic time sets meeting a single level of symmetric Lévy sheets. The spatial-target equivalence (1) in the general stable type-A class, including the logarithmic borderline and nonsymmetry, is the claimed new scope.

## 1. Stable densities, rectangular paths, and an energy bound

If \(p_1\) is the one-unit stable density, then \(p_1(0)>0\) in type A. Indeed the smooth density's positive set has support not contained in any halfspace. Choose finitely many points \(x_i\) of positivity whose convex hull has 0 in its interior, and positive coefficients \(c_i\) with \(\sum_i c_i x_i=0\) and \(\sum_i c_i^\alpha=1\) (normalize barycentric coefficients). The sum of independent copies of the stable variable scaled by \(c_i\) has the original law, by strict homogeneity, and convolution of the positive neighborhoods of the \(c_i x_i\) is positive at zero. Thus \(p_1\ge c>0\) near zero. The smooth bounded density at each positive volume and scaling follow from \(\Re\Psi\asymp|\xi|^\alpha\). We do not need positivity at all points of a fixed-volume law.

We work with the usual quadrant-right-continuous sheet built from the Gaussian/Poisson independently scattered representation. The following explicit path fact will ensure actual hitting. On any bounded parameter box, if \(\alpha<2\), truncate the Lévy–Itô representation at jump magnitudes \(2^{-k}\), retaining the drift and compensation. Each truncation is a continuous drift plus a finite sum of marked orthant indicators, hence is continuous at parameters no one coordinate of which equals an atom's corresponding coordinate. Successive truncation differences are centered compensated Poisson integrals with total full-box variance at most \(C 2^{-k(2-\alpha)}\). At a parameter \(t\), a difference is the conditional expectation of its full-box value given the noise in its lower rectangle. These conditional expectations commute in the slab sense detailed in §2 below. Iterated \(L^2\) maximal bounds on rational grids, then quadrant-right-continuity of the finite truncations, show that the expected supremum norm of the \(k\)-th difference is \(O(2^{-k(1-\alpha/2)})\). Hence the truncations converge uniformly almost surely, on each box of a countable exhaustion. This gives right continuity along coordinatewise approaches from above, and continuity at every \(t\) none of whose coordinate values coincides with the corresponding coordinate of any jump atom. The finite-dimensional laws of this version are those of the sheet by Lévy–Itô construction. For \(\alpha=2\) use the ordinary continuous Gaussian sheet.

Write \(A_t=\prod[0,t_j]\) and take all \(s,t\) in a compact box \(B\) away from the zero-coordinate boundary. Then
\[
 |A_s\triangle A_t|\asymp_B\|s-t\|_1 .
 \tag{2}
\]
For the lower bound choose a coordinate of greatest difference and take the slab between its two endpoints with the other coordinates restricted to their common lower lengths. For the upper bound sum all such coordinate slabs with the other coordinate lengths bounded above. Independence of the pieces gives
\[
 \big|\mathbb E e^{i\xi\cdot(S(s)-S(t))}\big|
   \le \exp[-c_B|\xi|^\alpha\|s-t\|_1],
 \tag{3}
\]
also for nonsymmetric stable increments. Let \(\mu\) be a deterministic probability on a bounded spatial target. Denote by \(\varphi_\epsilon\) the Gaussian density of covariance \(\epsilon I\), and define
\[
 \mathcal B_\epsilon(\mu)=\int e^{-\epsilon|\xi|^2}
       |\widehat\mu(\xi)|^2(1+|\xi|^2)^{-N\alpha/2}d\xi,\qquad
 \mathcal B(\mu)=\lim_{\epsilon\downarrow0}\mathcal B_\epsilon(\mu).
 \tag{4}
\]
For \(S^z=z+S\) let \(P_\lambda=\int P_z\,dz\) (initial Lebesgue translation). The smoothed occupation \(Z_\epsilon=\int_B\int\varphi_\epsilon(S^z(s)-y)\mu(dy)ds\) satisfies \(E_\lambda Z_\epsilon=|B|\) and
\[
 E_\lambda Z_\epsilon^2\le C_B\mathcal B_\epsilon(\mu).
 \tag{5}
\]
Indeed integrate the common translation first and apply Fourier inversion; after (3) the integral over the two times is at most \(C_B(1+|\xi|^\alpha)^{-N}\), comparable to the weight in (4).

The same upper second moment holds from the fixed start zero, up to a box-dependent constant. Decompose the two increments into their common rectangle \(A_s\cap A_t\), whose noise has uniformly bounded density since its volume is bounded below, and the two independent exclusive pieces. Integrating the common noise against the pair of Gaussians is bounded by the supremum of its density times convolution with \(\varphi_{2\epsilon}\) of the difference of the exclusive noises. Fourier inversion and (3) apply as before.

## 2. Capacity is necessary: one forward orthant suffices

Only a **full time box and a spatial target** are at issue here, so one forward orthant is sufficient, unlike the usual method for arbitrary joint time-space targets. Fix a box \(B_0\) away from zero and a larger observation box \(B\) allowing \(t+[0,\delta]^N\subset B\) whenever \(t\in B_0\) or slightly above it. For the occupation on \(B\), condition on \(\mathcal F_t=\sigma(z,M\text{ on }A_t)\). This filtration has the needed \(L^2\) maximal inequality: inside a fixed larger box with coordinate upper bounds \(b_j\), the coordinate projection at \(t_j\) conditions on \(z\) and all the noise in the slab \(r_j\le t_j\). Two such projections commute, with product conditioning on the intersection, by partition into the two slab differences, intersection and exterior and using independence of the noise on the resulting disjoint regions. Induct over coordinates to get conditioning on \(A_t\). Each one-coordinate family is an ordinary filtration. Positivity and iterated Doob yield \(\|\sup_{t\ {\rm rational}}E_\lambda[Z_\epsilon\mid\mathcal F_t]\|_2\le 2^N\|Z_\epsilon\|_2\) by first using finite grids. The same proof under probability applies to the compensated truncations in §1. When a Lebesgue shift is present one disintegrates on \(z\) to use the usual probability-space inequality.

Given \(\mathcal F_t\), for \(u\in[0,\delta]^N\) the forward increment \(S(t+u)-S(t)\) is independent, a stable variable of volume \(\Lambda(t,u)=|A_{t+u}|-|A_t|\asymp\sum u_j\). Hence, writing \(M_\epsilon(t)=E_\lambda[Z_\epsilon\mid\mathcal F_t]\),
\[
 M_\epsilon(t)\ge\int\mu(dy)\int_{[0,\delta]^N}
   (p_{\Lambda(t,u)}*\varphi_\epsilon)(y-S^z(t))\,du .
 \tag{6}
\]
For \(r=|w|+\sqrt\epsilon\) small, the inner integrated kernel at \(w\) is bounded below by \(c r^{-(d-N\alpha)}\) if \(d>N\alpha\), and by \(c\log(1/r)\) if \(d=N\alpha\). Indeed if \(\Lambda\ge C r^\alpha\), restrict the Gaussian convolution to \(|v|\le\sqrt\epsilon\), where \(p_{\Lambda}(w-v)\ge c\Lambda^{-d/\alpha}\) by positivity near zero and scaling. Integrating over the positive simplex of \(\sum u_j\in[C'r^\alpha,\delta]\) gives \(\int r_1^{N-1-d/\alpha}dr_1\), with uniform constants for the allowed \(t\).

The Bessel kernel with Fourier weight \((1+|\xi|^2)^{-N\alpha/2}\), convolved with \(\varphi_{2\epsilon}\), is bounded above by a constant plus the preceding near-zero lower-bound function. One quick verification uses the heat representation of the Bessel kernel, with integrand \(v^{N\alpha/2-1}e^{-v}\varphi_{2v+2\epsilon}(w)\,dv\). The portion \(v\le\epsilon\) is \(O(\epsilon^{(N\alpha-d)/2}e^{-|w|^2/(C\epsilon)})\); from \(\epsilon\) to 1 integrate \(v^{(N\alpha-d)/2-1}e^{-|w|^2/(Cv)}\), and the rest is bounded. This proves the matching power or logarithm upper for small \(|w|+\sqrt\epsilon\), and a uniform bound away from zero. The case \(d<N\alpha\) requires no necessity argument, since then (4) is finite for every probability.

Suppose now that a hit of \(F\) in \(B_0\) has positive mass under \(P_\lambda\). Restrict to \(|z|\le A\) for finite positive mass \(q\), and take \(\mu\) to be the law of a measurable selected hit point \(x=S^z(T)\) conditional on this event. Such selection is available from the analytic hitting event on the càdlàg sheet path space (use completed measures). Approximate \(T\) by rational vectors from coordinatewise above, where the sheet converges to its actual value. The right side in (6) converges at this \(x\) by dominated convergence at fixed \(\epsilon>0\), since the kernels are bounded by \(\|\varphi_\epsilon\|_\infty\), stable volume varies continuously, and future integration stays in \(B\). Thus at the hit the smoothed Bessel potential of \(\mu\) is at most \(C(1+\sup_{t\ {\rm rational}}M_\epsilon(t))\). Integrate over the hit event to get \(q\mathcal B_\epsilon(\mu)\le Cq+C\sqrt{q\mathcal B_\epsilon(\mu)}\), by (5) and the maximal bound. It follows that \(\mathcal B(\mu)<\infty\). For the fixed start on \(B_0\), decompose \(S(t)\) into the common independent noise \(M(Q_0)\), for a small lower rectangle \(Q_0\subset A_t\) for all \(t\in B_0\), and the remaining field. The anchor \(M(Q_0)\) has a Lebesgue density; a positive fixed-start hit probability then implies positive \(P_\lambda\)-mass of hits for the same box, merely by integrating its density instead of Lebesgue measure. Exhausting the quadrant by interior boxes proves the necessity globally for both interpretations.

## 3. Positive capacity gives a fixed-start actual hit

Choose compact \(F_0\subset F\) carrying a probability \(\mu\) with \(\mathcal B(\mu)<\infty\) (by tightness and normalized restriction, since the spatial Bessel kernel is nonnegative). Choose a time box \(B=[b,2b]^N\) with \(b\) so large that scaled copies of every \(y\in F_0\), even after bounded mollifier displacement, are in the positivity neighborhood of \(p_1\). Then at start zero
\[
 \mathbb E Z_\epsilon\ge c_B>0,\qquad \mathbb E Z_\epsilon^2\le C_B\mathcal B(\mu)
 \quad(0<\epsilon\le1)
 \tag{7}
\]
by the stable one-time densities and the second moment in §1. 

For completeness preserve actual continuity through the smoothing limit. In the Poisson representation on a box containing \(B\), for each \(j,k\) remove from \(B\) the open strips of coordinate \(j\) within \(\delta_{jk}\) of any jump atom of size \(>2^{-k}\). Use only atoms outside \(Q_0=[0,b/2]^N\) and take \(\delta_{jk}<b/4\); atoms in \(Q_0\) cannot give a discontinuity at any point in \(B\). Choose the positive widths so that the probability of deletion at any fixed deterministic time in \(B\) is at most \(\eta\), using \(\sum_{j,k}C_B\delta_{jk}\nu(\{|v|>2^{-k}\})<\eta\). The good set \(B_{\rm good}\) is one random compact, independent of \(M(Q_0)\), on which the sheet is continuous at every retained site by §1. Conditional on noise outside \(Q_0\), the density of \(M(Q_0)\) is uniformly bounded, so the expected occupation loss upon deletion is at most \(C_B |B|\eta\), **uniformly** in \(\epsilon\). Choose \(\eta\) small against the first bound of (7). For a Gaussian sheet no deletions are necessary.

The remaining occupation has first moment bounded away from zero and second bounded by (7). On the event \({\rm dist}(S(B_{\rm good}),F_0)>r\) its value is at most \(|B|(2\pi\epsilon)^{-d/2}e^{-r^2/(2\epsilon)}\), which tends to zero at fixed \(r>0\). Cauchy–Schwarz gives a positive uniform lower probability of distance \(\le r\). Let \(r\downarrow0\); since the good time set is the same compact throughout, and the actual sheet is continuous there, a common point is attained with positive probability. The good set is measurably specified by the countably many Poisson strips; the distance-minimum events are analytic and may be taken in the completed probability space.

The independent-bottom-rectangle argument from §2 shows positive fixed-start probability implies positive initial-Lebesgue hit mass on such a box, equivalent by Fubini to \(\mathbb P(|F-S(B)|>0)>0\). Conversely, the necessity argument rules this out for zero capacity on every interior box. Apply the same conclusion to \(-F\) and reflect to give the plus-sign set in (1). Thus all three statements in (1) are established, including their Borel extension; the unbounded or nonclosed cases follow by an exhaustion for necessity and compact finite-energy restrictions for sufficiency.

**Priority scope.** Ehm's type-A hypotheses and known point cases, the Brownian special case of Khoshnevisan–Shi, and the symmetric Lévy-sheet level-time estimates of Khoshnevisan–Nualart are credited above. Targeted searches for Conjecture 3.12, stable-sheet spatial hitting, and a type-A Bessel–Riesz equivalence found these rather than an arbitrary spatial-target law for non-Gaussian type-A sheets. The full-box forward-time potential in (6) and the fixed-start jump-strip argument in §3 are the key differences from the companion additive space-time theorem.
