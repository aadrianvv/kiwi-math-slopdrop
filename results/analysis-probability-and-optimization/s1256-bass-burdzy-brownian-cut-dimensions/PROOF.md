# Logarithmic size of Brownian cut times and dimension of their normals

Let \(B\) be standard Brownian motion on \([0,1]\) in \(\mathbb R^d\), \(d\ge3\). A strict cut is a pair \((t,u)\in(0,1)\times S^{d-1}\) with
\[
 u\cdot(B_r-B_t)<0\quad(0\le r<t),\qquad
 u\cdot(B_r-B_t)>0\quad(t<r\le1).
\]
Write \(C_d\) for the time set and \(U_d\) for the direction set; write \(C_d^{\rm w},U_d^{\rm w}\) when weak inequalities are permitted. With \(g_s(r)=(1+\log_+(1/r))^{-s}\) and \(g_s(0)=0\), let \(\dim_{\log}\) denote the Hausdorff dimension for these logarithmic gauges.

**Theorem.** Almost surely \(\mathcal H^{g_{d-1}}(C_d^{\rm w})<\infty\), in fact with finite expectation, and \(\dim_H U_d^{\rm w}\le d-2\). With positive probability, simultaneously
\[
 \dim_{\log} C_d\ge d-2,\qquad \dim_H U_d=d-2 .
\]
For the local-cut sets, allowing the two sided inequalities on some neighborhood of the cut time, the bounds \(d-2\le\dim_{\log} C_d^{\rm loc}\le d-1\) and the equality \(\dim_H U_d^{\rm loc}=d-2\) hold almost surely, even restricting the local cuts to any nonempty open time interval. The global time set can be empty, with positive probability.

**Original scope.** [Bass–Burdzy, *Cutting Brownian Paths*, Mem. AMS 137 (1999), no. 657, p. 91, Open Problem 1](https://digital.lib.washington.edu/researchworks/bitstreams/80280261-9e51-4059-9bba-57c4f1bd44ae/download#page=95) ask for the logarithmic Hausdorff dimension of these opposite-side cut times, which were known to have ordinary dimension zero. Their Theorem 0.6 credits Pemantle with positive-probability existence in \(d\ge3\), and [Theorem 0.7](https://digital.lib.washington.edu/bitstreams/80280261-9e51-4059-9bba-57c4f1bd44ae/download#page=7) excludes even weak local cut lines in \(d=2\). The theorem here gives a one-unit bracket for the old logarithmic time question, not its exact value. It determines the ordinary dimension of the associated directions in the stated senses. The [same-side convex-hull contact theorem](../s0559-brownian-hull-grid-and-log-dimension/brownian-convex-hull-contact-logarithmic-dimension.md) is a different result, and its discrete upper-bound device is reused in §1. Bass–Burdzy's Lemma 9.1 (pp. 89–90) already uses a two-approximate-plane angular power estimate and a reciprocal-angle summation in the stopping-time existence proof. The deterministic two-time energy and its dimension applications below are distinct.

## 1. Time upper bound

Partition into closed intervals \(I=[a,a+h]\), \(h=1/n\), and put \(M=\sup_{0\le r\le h}|B_{a+r}-B_a|\). The outside pieces
\[
 W_1(r)=B_{a-r}-B_a,\quad
 W_2(r)=B_{a+h}-B_{a+h+r}
\]
of durations \(L_1=a,L_2=1-a-h\) are independent Brownian motions and independent of the cell increments; the second has been reflected. A weak cut in the cell forces a unit \(u\) with \(u\cdot W_i\le2M\) simultaneously over both paths. Put \(v=h+M^2\). Conditionally on the cell, for each arm sample at \(0,v,\ldots,\lfloor L_i/v\rfloor v\) and add a single independent \(G_i\sim N(0,vI_d)\) to all its positions. Given the arms and any feasible \(u\), the two projections \(u\cdot G_i<-3\sqrt v\) have a fixed joint probability; then the shifted samples strictly exclude zero from their joint convex hull. Conditionally on the cell, the shifted arm samples are exactly the partial sums of independent Gaussian walks with lengths \(m_i=1+\lfloor L_i/v\rfloor\).

The product absorption formula [Kabluchko–Vysotsky–Zaporozhets, GAFA 2017, Theorem 2.9](https://arxiv.org/pdf/1510.04073#page=9) bounds that exclusion probability by \(C_d(1+\log(2+m_1+m_2))^{d-1}/\sqrt{m_1m_2}\). In their coefficient formula factor out the constant coefficient, which after normalization is \(\prod_i 4^{-m_i}\binom{2m_i}{m_i}\), and bound the elementary symmetric sums in \(1/(2j-1)\) of degrees at most \(d-1\) by the appropriate powers of their sum; bounded totals below \(d\) are harmless. General position is automatic for the Gaussian increments, whose selected partial sums have nonsingular joint covariance. Since \(v\ge h\), \(m_i\ge(1+L_i/v)/2\), and \(\mathbb E v=O_d(h)\), averaging gives
\[
 \mathbb P(I\cap C_d^{\rm w}\ne\varnothing)
 \le C_d\frac{h(1+\log n)^{d-1}}{\sqrt{(a+h)(1-a)}}.
\]
The bound at the two endpoint cells follows by the same \(m_i\ge1\) argument. Summing uses \(\sum_{j=0}^{n-1}[(j+1)(n-j)]^{-1/2}=O(1)\). The expected grid cover count is \(O_d((1+\log n)^{d-1})\); Fatou on these covers proves the claimed finite critical Hausdorff measure and the time upper bound.

## 2. Opposite-side time/angle bound

Restrict \(t,s\in J=[1/3,2/3]\). For \(\epsilon>0\) let \(A_\epsilon(t,u)\) mean the two cut inequalities with thresholds \(+\epsilon\) on the past and \(-\epsilon\) on the future. For fixed \(t,u\), the two one-dimensional pieces in displacement from \(B_t\) are independent Brownian motions. Reflection gives \(\mathbb P(A_\epsilon(t,u))\asymp\epsilon^2\) uniformly on \(J\times S^{d-1}\) as \(\epsilon\downarrow0\).

Two elementary survival bounds will be used. For a \(d\)-dimensional Brownian motion \(W\) started at zero, any unit \(u\), \(0\le q\le3\), and \(L>0\),
\[
 \mathbb E\big[(1+|W_L|/\sqrt L)^q;\ \sup_{r\le L}u\cdot W_r\le\epsilon\big]
 \le C_d\min(1,\epsilon/\sqrt L).
 \tag{1}
\]
Indeed scale to \(L=1\); for \(b=\epsilon/\sqrt L\le1\) the killed scalar density at \(x\le b\) is \(\phi(x)-\phi(2b-x)\le 2b(b+|x|)\phi(x)\), and the other coordinates are independent Gaussians. The unrestricted moment treats larger \(b\).

For unit vectors \(u,w\) with angle \(\theta\), put \(p=p(\theta)=\pi/(\pi-\min(\theta,\pi/3))\in[1,3/2]\). A Brownian motion from zero whose two projections on \(u,w\) each stay \(\le b\) for a time bounded below by \(1/4\) has probability at most \(C b^p\). For \(\theta=0\) use reflection. For larger angles, Slepian comparison on finite time grids increases the probability when the angle is reduced to \(\pi/3\), because the cross covariances grow and the within-direction covariances do not change; then pass to continuous paths. For \(\theta\in(0,\pi/3]\) the constraints in the plane of the normals make a translated wedge of opening \(\pi-\theta\), with starting distance \(O(b)\) from its apex. The uniform wedge bound \(C\min(1,\rho^p)\) for starting distance \(\rho\) and unit duration follows from [Bañuelos–Smits, *Brownian motion in cones*, Lemma 1](https://link.springer.com/content/pdf/10.1007/s004400050111.pdf#page=5): in the wedge heat kernel, integrate the absolute Bessel series using \(I_\nu(z)\le(z/2)^\nu e^z/\Gamma(\nu+1)\); the integrals are bounded by \(C\sum_{k\ge1}\rho^{kp}\Gamma(kp/2+1)/\Gamma(kp+1)\le C'\rho^p\) for \(\rho\le1\), uniformly in \(p\in[1,3/2]\). Time scaling and the trivial large-\(b\) bound give the assertion. One may increase \(b\) by a factor two to work in open wedges.

Let \(t<s\), \(\Delta=s-t\), \(D=B_s-B_t\). Conditionally on the middle segment's increments, the outer left and right increments from the respective endpoints are independent Brownian motions. The left arm is required by \(A_\epsilon(t,u)\cap A_\epsilon(s,w)\) to obey its \(u\)-bound \(\epsilon\), and the other \(w\)-bound is at most \(\epsilon+|D|\). After reflecting the right arm, its own \(w\)-bound is \(\epsilon\) and the other \(u\)-bound is at most \(\epsilon+|D|\). For \(\Delta\ge\epsilon^2\), run each arm for \(b_0=\min(\Delta,1/12)\), testing only its own constraint; after this time and given its displacement \(Z\), the rest is independently confined by both projected upper bounds \(\epsilon+|D|+|Z|\). There is at least \(1/4\) time remaining on both outer arms. The wedge estimate and (1), with \(b_0\asymp\Delta\), bound the probability on each outer arm by
\[
 C_d\,\frac{\epsilon}{\sqrt\Delta}(\epsilon+|D|+\sqrt\Delta)^p.
 \tag{2}
\]
In the middle, the first half forward from \(t\) must respect the future \(u\)-bound from \(t\), and the second half backwards from \(s\) must respect the past \(w\)-bound from \(s\). These excursions in increments are independent. If \(H\) is their pair of one-sided constraints then (1) gives
\[
 \mathbb E\big[(\epsilon+\sqrt\Delta+|D|)^{2p};H\big]
 \le C_d(\epsilon/\sqrt\Delta)^2\Delta^p,
\]
because \(D\) is the difference of the endpoint displacements of the two halves and \(2p\le3\). Multiplying (2) twice and integrating yields
\[
 \mathbb P(A_\epsilon(t,u)\cap A_\epsilon(s,w))
 \le C_d\epsilon^4\Delta^{-1+(p-1)}\qquad(\Delta\ge\epsilon^2).
 \tag{3}
\]
For \(\Delta<\epsilon^2\), skip the initial one-sided segments and apply the equal enlarged two-projection bound \(\epsilon+|D|\) to both outer arms from their start. The Gaussian moment of \(D\) gives instead \(C_d\epsilon^{2p}\). These bounds require genuinely opposite cuts, with the right arm flipped and both **different** middle endpoint constraints kept. Here \(p-1\ge c\theta\) on \([0,\pi]\).

## 3. Strict cuts carrying finite energy

Let \(\sigma\) be normalized spherical measure and
\[
 \Lambda_\epsilon(dt,du)=\epsilon^{-2}{\bf1}_{A_\epsilon(t,u)}\,dt\,\sigma(du),\qquad t\in J .
\]
Its expected mass is bounded above and below by positive constants. For \(0\le s_0<d-2\), the expected time-marginal energy with kernel \((1+\log(1/|t-s|))^{s_0}\) is uniformly bounded. Indeed the angle has density proportional to \(\sin^{d-2}\theta\); integrating (3) after normalization by \(\epsilon^{-4}\) gives the bound \(C_d\Delta^{-1}(1+\log(1/\Delta))^{-(d-1)}\) for \(\Delta\ge\epsilon^2\). Integrating with the energy kernel is finite since \(s_0<d-2\). The close range uses the angular integral of \(\epsilon^{2p}\), at most \(C_d\epsilon^2(1+\log(1/\epsilon))^{-(d-1)}\), and \(\int_0^{\epsilon^2}(1+\log(1/\Delta))^{s_0}\,d\Delta=O_{s_0}(\epsilon^2(1+\log(1/\epsilon))^{s_0})\). In particular the total mass has uniformly bounded second moment. Similarly the angular-marginal Riesz energy of each order \(0<q<d-2\) has uniformly bounded expectation: integrate the normalized pair bounds over times first, using \(\int_0^{1/3}\Delta^{-1+c\theta}\,d\Delta\le C/\theta\) and the close range bound \(O(\epsilon^{2p-2})\le C\). Thus the angular energy is bounded by the integral of \(C\theta^{-q}(1+1/\theta)\sin^{d-2}\theta\), finite in the indicated range.

The joint laws of the Brownian path and \(\Lambda_\epsilon\) are tight in continuous paths times finite measures on the compact \(J\times S^{d-1}\). Pass to a weak subsequential limit and, for the proof, couple by Skorokhod to obtain uniform path and weak measure convergence. Total mass is uniformly integrable, so the limiting measure \(\Lambda\) has positive expected mass, hence positive mass with positive probability. Closed inequalities and uniform path convergence put it on weak cuts: the maximum of the two violations is jointly continuous in path, time and normal. Truncation of the nonnegative energy kernels and Fatou give finite time and angular energies simultaneously for a countable dense sequence of exponents below \(d-2\).

In fact \(\Lambda\)-almost every cut is strict. Fix \(0<\eta<1/3\). At every deterministic \(t,u\), conditioned on \(A_\epsilon(t,u)\), the two gap processes, time-reversed on the past and with their appropriate signs, are independent scalar Brownian motions conditioned to stay above \(-\epsilon\) over durations \(t,1-t\). After scaling and shifting by \(\epsilon\), their laws converge uniformly over these durations to the unit Brownian meander as the initial displacement tends to zero, by [Durrett–Iglehart–Miller, Theorem 2.1](https://doi.org/10.1214/aop/1176995895). The meander is strictly positive on any compact positive-time interval. Consequently the expected \(\Lambda_\epsilon\)-mass where either gap has minimum \(\le 2\gamma\) on its part at least \(\eta\) away from the contact tends to zero as first \(\epsilon\downarrow0\) and then \(\gamma\downarrow0\): the conditional bad probabilities have this property uniformly in \(t,u\), and \(\epsilon^{-2}\mathbb P(A_\epsilon)\le C\). For passage to \(\Lambda\), integrate a continuous cutoff of each such minimum, equal to one for minima \(\le0\) and vanishing above \(2\gamma\). The trimmed minimum is continuous in the path, time and normal; Fatou and then \(\gamma\downarrow0\) give zero limiting mass at these failures. Countably many \(\eta\downarrow0\) yield the strict assertion.

On the positive-mass event, the time energy bound and the mass distribution principle give logarithmic Hausdorff dimension at least \(d-2\). Explicitly, finite energy of exponent \(s_0\) makes the potential bounded on a set of positive marginal mass, where balls of radius \(r\) have mass at most a constant times \(g_{s_0}(r)\). The same argument with the Riesz energy gives ordinary angular dimension at least \(d-2\). Taking exponents approaching \(d-2\) in the same limit establishes both lower bounds together.

## 4. Exact angular upper and global versus local

For any deterministic two-plane \(E\), the projection on \(E\) is planar Brownian motion. Bass–Burdzy Theorem 0.7 rules out any weak local cut direction in its great circle. By Fubini, almost surely the weak global normal set, or the weak local normal set, avoids almost every great circle. Measurability follows by projecting the closed weak-cut relation on compact inner time intervals (and for local cuts taking a countable union over rational window endpoints).

Use a projective chart \([x:1]\in\mathbb {RP}^{d-1}\), \(x\in\mathbb R^{d-1}\), for unoriented directions; this changes neither dimension nor the great-circle avoidance property. The projective lines become affine lines \(x_0+\mathbb R v\), \(x_0\in v^\perp\). Haar measure on planes in this chart is equivalent locally to the product of uniform line-direction measure and Lebesgue measure on \(v^\perp\): the smooth correspondence sends \((v,x_0)\), modulo sign of \(v\), to \(\operatorname{span}\{(v,0),(x_0,1)\}\). Thus the chart normal set projects to a Lebesgue-null subset of \(v^\perp\) for almost every \(v\). The [Marstrand–Mattila projection theorem](https://doi.org/10.5186/aasfm.1975.0110) implies its Hausdorff dimension is at most \(d-2\). Use finitely many projective charts and countably many relatively compact coordinate pieces. This proves the angular upper, even for the weak cuts.

The local time upper follows from the countable union over rational subintervals of weak cuts. For the local lower and angular equality, any open interval contains infinitely many disjoint deterministic intervals in which the independent Brownian increments, after scaling, give the positive-probability joint lower bound from §3. Almost surely some interval succeeds; take a countable base of open intervals. By contrast, the full \([0,1]\) cut set is empty on an event of positive probability: require each of the first and last half-path hulls to contain a fixed ball around zero and require \(B_1\) in its interior. These are assured by finitely many observations in small neighborhoods of two surrounding simplices and the endpoint near zero, an event of positive Gaussian probability. For \(t\le1/2\), \(B_0=0\) is in the interior of the future hull, which precludes a separating hyperplane; for \(t\ge1/2\), use \(B_1\) in the interior of the past hull.