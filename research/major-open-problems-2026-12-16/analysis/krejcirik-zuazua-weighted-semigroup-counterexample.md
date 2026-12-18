# No common input weight makes subcritical heat flow faster: counterexamples and an exact radial criterion

**Theorem.** In every dimension \(d\ge2\) there exist \(H_j=-\Delta+V_j\) on \(L^2(\mathbb R^d)\), \(j=0,+\), with smooth bounded real radial potentials tending to zero at infinity, such that both spectral bottoms are zero, \(H_0\) is null-critical, and \(H_+\) satisfies a strictly positive smooth Hardy inequality. There are \(t_m\to\infty\) and \(c>0\) such that for **every** positive measurable finite weight \(w\),
\[
 \|e^{-t_mH_+}\|_{L^2(w\,dx)\to L^2(dx)}
 \ \ge\ c\,\|e^{-t_mH_0}\|_{L^2(w\,dx)\to L^2(dx)}.
 \tag{1}
\]
This uses extended operator norms; a weight for which the norms are not finite cannot supply a finite quotient tending to zero. The same times work for all weights.

This gives a negative answer to the **semigroup conjecture**, Conjecture 1 of [Krejčiřík's 2015 AIM problem sheet](https://nsa.fjfi.cvut.cz/problems/04_AIM_2015/2015-18/2015-18_AIM_Krejcirik_2.pdf#page=1), which restates the conjecture at the end of [Krejčiřík–Zuazua, §6, corrected June 2009 preprint, published 2010](https://arxiv.org/pdf/0906.3359v2#page=33). The sibling local **heat-kernel** comparison (Conjecture 2 there, [Fraas–Krejčiřík–Pinchover 2010](https://arxiv.org/abs/0912.4337), Conjecture 1) has an earlier counterexample manuscript by [Kaiwen Jin, Oct. 2026](https://raw.githubusercontent.com/MColbrook/AIM/24edaadc6bb272737d8da0745c662c992db07b22/research/solutions/217-critical-subcritical-heat-ratio/paper/main.tex), on the line; its theorem concerns only the diagonal heat-kernel ratio, not the weighted norm conjecture. Our examples also give local heat-kernel ratio divergence along a subsequence, but that is not a new disproof count. Targeted priority searches for the weighted-norm variant did not identify an exact antecedent.

## 1. Gaussian kernels give an all-weight norm test

Let \(a_j(s,x)=k_j(s,x,x)\) where \(k_j\) is the Schrödinger heat kernel with respect to \(dx\). Suppose it satisfies the normalized Gaussian estimates
\[
 c_j[a_j(s,x)a_j(s,y)]^{1/2}e^{-C_j|x-y|^2/s}
 \le k_j(s,x,y)\le
 C_j[a_j(s,x)a_j(s,y)]^{1/2}e^{-c_j|x-y|^2/s}.
 \tag{2}
\]
The examples below have these estimates uniformly for all \(s>0\). Partition \(\mathbb R^d\) into grid cubes of side \(r=\sqrt{2t}\), and put
\[
 M_j(t,w)=\sup_Q\int_Q\frac{a_j(2t,x)}{w(x)}\,dx.
\]
Then, with constants from (2) and dimension only,
\[
 \|e^{-tH_j}\|_{L^2(w)\to L^2}^{\,2}\asymp M_j(t,w).
 \tag{3}
\]
Indeed for \(f\) in the dense intersection \(L^2(w\,dx)\cap L^2(dx)\), the squared output norm is the quadratic form with kernel \(k_j(2t,x,y)\). For the lower bound choose \(f=\sqrt{a_j(2t,\cdot)}/w\) on a chosen cube, first restricted to \(M^{-1}\le w\le M\). For \(x,y\) in this cube the exponential lower factor in (2) is uniformly positive, and the quadratic-form quotient is at least a fixed multiple of the restricted cube integral. Let \(M\to\infty\). The test is in both spaces (the diagonal heat kernel is locally bounded); this also proves the lower bound when the quotient is infinite.

For the upper bound it suffices by positivity to use \(|f|\). Label the cubes by \(\nu\in\mathbb Z^d\) and set \(b_\nu=\|f\mathbf1_{Q_\nu}\|_{L^2(w)}\). For \(x\in Q_\nu,y\in Q_\eta\) the Gaussian factor is at most \(Ce^{-c'|\nu-\eta|^2}\). By Cauchy–Schwarz,
\(\int_{Q_\nu}|f|\sqrt{a_j(2t,\cdot)}\,dx\le M_j^{1/2} b_\nu\).
The Gaussian discrete kernel has bounded Schur sums, so the total quadratic form is at most \(C M_j\sum_\nu b_\nu^2\). First prove this on compactly supported \(L^2\) inputs bounded away from infinite weight ratios, and then extend by density. This proves (3), and in particular a diagonal inequality \(a_+(2t,x)\ge c_0 a_0(2t,x)\) for all \(x\) implies the corresponding operator norm inequality uniformly over all \(w\).

## 2. Radial ground-state weights: a sharp existence criterion

Let \(\rho_j(r)>0\) be smooth radial densities on \(\mathbb R^d\) satisfying
\[
 |r(\log\rho_j)'(r)|\le\alpha<d\qquad(r>0).
 \tag{4}
\]
Set \(\varphi_j=\sqrt{\rho_j}\), \(V_j=\Delta\varphi_j/\varphi_j\), and use the nonnegative Friedrichs ground-state form realization of \(H_j=-\Delta+V_j\). The ground-state identity on compact smooth tests is
\[
 Q_j(\varphi_j u)=\int_{\mathbb R^d}|\nabla u|^2\rho_j\,dx ,
\]
by integration by parts. Multiplication by \(\varphi_j\) is a unitary from \(L^2(\rho_j\,dx)\) to \(L^2(dx)\), taking the weighted Dirichlet form closure to that realization and giving \(k_j(s,x,y)=\varphi_j(x)\varphi_j(y)p_j(s,x,y)\) for the weighted heat kernel \(p_j\).

Integrating (4) bounds ratios of the density between radii \(r,R\) by both powers \((R/r)^{\pm\alpha}\). On centered balls, averaging \(\rho_j\) or its reciprocal gives respective bounds comparable to their values at the outer radius: for the upper bound integrate \(r^{d-1-\alpha}\), and for the lower use the outer half shell. On \(B(x,R)\) far from zero (\(|x|\ge2R\)), the density is uniformly comparable to \(\rho_j(|x|)\). For \(|x|<2R\), the ball lies in \(B(0,3R)\), and a fixed fraction of its volume has radius at least \(R/4\). This proves
\[
 \int_{B(x,R)}\rho_j\,dx\asymp R^d\,\rho_j(\max(|x|,R)).
 \tag{5}
\]
The same proof applies to \(1/\rho_j\), so \(\rho_j\in A_2\). Thus the measure is doubling with a scale-invariant \(L^2\) Poincaré inequality by [Fabes–Kenig–Serapioni, Theorem 1.5](https://doi.org/10.1080/03605308208820218). The Euclidean metric is complete and is the intrinsic metric of the weighted form. The two-sided Gaussian theorem for complete weighted manifolds [Grigor'yan–Saloff-Coste, Theorem 2.7](https://www.math.uni-bielefeld.de/~grigor/vc1eps.pdf#page=6) therefore applies to \(p_j\). Equations (2) and (5) give
\[
 a_j(s,x)\asymp
 \frac{\rho_j(|x|)}{r^d\,\rho_j(\max(|x|,r))},\qquad r=\sqrt s .
 \tag{6}
\]

Put \(R(r)=\rho_0(r)/\rho_+(r)\). There exists a positive common \(w\) for which the weighted semigroup norm ratio tends to zero **if and only if \(R(r)\to0\)**. To see sufficiency take \(w=e^{|x|^2}\). Formula (6) and (4), for \(r\ge1\), bound the full-space integral of \(a_j(s,x)/w(x)\) by
\[
 \frac{C}{r^d\rho_j(r)}
 \int_{\mathbb R^d}\rho_j(|x|)(1+|x|)^\alpha e^{-|x|^2}dx
 \ \lesssim\ \frac1{r^d\rho_j(r)} .
\]
For the reverse bound use a fixed positive-volume subset of the first cube near the origin. Then (3) gives exactly the stated vanishing when \(R\to0\).

For necessity, if \(R\) does not tend to zero, there exist \(r_m\to\infty\) with \(R(r_m)\ge c_0\max_{0\le u\le r_m}R(u)\). If \(R\) is unbounded use radii at successive past records; if bounded use positive limsup. For \(|x|\le r_m\), (6) gives \(a_+(r_m^2,x)/a_0(r_m^2,x)\gtrsim R(r_m)/R(|x|)\ge c_0\). For \(|x|>r_m\) both diagonals are comparable to \(r_m^{-d}\). Use (3) at \(t_m=r_m^2/2\). This proves (1) in the full radial class whenever \(R\not\to0\).

## 3. The smooth critical/subcritical pair

Take the common base \(\rho_*(r)=(1+r^2)^{(2-d)/2}\). Let \(\eta\) be a smooth periodic function taking values in \([0,1]\) with nontrivial flat arcs at both 0 and 1. For \(r\) sufficiently large use
\[
 \rho_0(r)=\rho_*(r)(\log r)^{4\eta(\log\log r)},\qquad
 \rho_+(r)=\rho_*(r)(\log r)^2 .
 \tag{7}
\]
For small \(r\) omit the logarithmic factors, interpolating with a smooth cutoff \(\chi((\log r)/L)\) in their logarithms, where \(\chi\) goes from 0 to 1 on \([1,2]\), and \(L\) is large. This yields smooth positive radial densities. The derivatives in \(\log r\) of their added logarithms are \(O(\log\log r/\log r)\) at infinity and \(O(\log L/L)\) in the transition region; the base logarithmic derivative has magnitude at most \(d-2\). Therefore (4) holds, for example with \(\alpha=d-1\). The potentials are bounded, smooth, and tend to zero, as follows from the same first derivative estimates and bounded second derivatives in \(\log r\); the radial Laplacian there is \(r^{-2}[\partial_{\log r}^2+(d-2)\partial_{\log r}]\). Compact radial test cutoffs equal to one in \(B(0,r)\) and zero outside \(B(0,2r)\) have ground-state-form Rayleigh quotients at most \(C/r^2\) by (5). Both spectral bottoms are therefore zero.

For \(j=+\) the quantity \(G_+(r)=\int_r^\infty [u^{d-1}\rho_+(u)]^{-1}du\) is finite for every \(r>0\). For each angular direction, write a compact test \(u(r,\theta)\) as the integral of its radial derivative from infinity and apply Cauchy–Schwarz with this radial weight:
\[
 |u(r,\theta)|^2\le G_+(r)
       \int_r^\infty |\partial_su(s,\theta)|^2s^{d-1}\rho_+(s)\,ds .
\]
The integral \(C_*=\int_0^\infty e^{-r^2}r^{d-1}\rho_+(r)G_+(r)\,dr\) is finite: near zero the possible divergence of \(G_+(r)\) is \(O(r^{2-d})\) if \(d>2\) or logarithmic if \(d=2\), while at infinity the exponential dominates. Integrating the inequality shows \(H_+\ge C_*^{-1}e^{-|x|^2}\) in the original coordinates by the ground-state identity. Thus the required smooth strictly positive Hardy weight exists.

For \(j=0\), \(r^{d-1}\rho_0(r)\asymp r\) on the flat zero-plateau intervals of \(\eta(\log\log r)\), and \(\int^\infty dr/(r^{d-1}\rho_0(r))=\infty\): in \(t=\log r\), the corresponding intervals for \(t\) have infinite total length. Fix a ball around the support of any nontrivial nonnegative test potential, use a radial cutoff equal to one there, and let it decrease to zero by integrating \(1/(r^{d-1}\rho_0(r))\) out to larger radii and normalizing. Its ground-state energy tends to zero (the energy is the reciprocal of the growing radial integral times the sphere area). Approximate by smooth cutoffs, retaining the value one on the fixed support. Subtracting that test potential gives a negative form value, exactly criticality in the AIM formulation. The weighted volume is infinite, so an \(L^2(dx)\) zero mode is impossible: zero ground-state energy would force the divided eigenfunction to be constant, and \(\varphi_0\notin L^2(dx)\). Hence \(H_0\) is null-critical.

Finally \(R(r)=(\log r)^{4\eta(\log\log r)-2}\) for large \(r\). Along the one-plateaus it is unbounded. Section 2 gives (1), refuting the weighted semigroup conjecture in each \(d\ge2\).