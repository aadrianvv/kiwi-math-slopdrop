# Extreme Brownian diameter: joint endpoint clocks and overshoot

Let \(B\) be standard Brownian motion in fixed dimension \(d\ge1\) on \([0,1]\), let \(D=\max_{0\le s\le t\le1}|B_t-B_s|\), and select a maximizing \((S,T)\), for example the lexicographically first pair. Such a selection is Borel by compactness and the measurable maximum principle applied successively to the two coordinates. Put \(Q_d(r)=\Pr(|N(0,I_d)|>r)\).

**Theorem.** One has \(\Pr(D>r)\sim 4Q_d(r)\) as \(r\to\infty\). Conditionally on \(D>r\), there is the joint limit
\[
 \big(r^2S,\ r^2(1-T),\ r(D-r),\ r(|B_1|-r)\big)
 \ \Longrightarrow\ (A_1,A_2,E,E-M_1-M_2).
\]
Here \(E\) is rate-one exponential, independent of the two independent pairs \((M_i,A_i)\) with joint Laplace transform
\[
 \mathbb E e^{-aM_i-bA_i}=\frac{1}{a+\sqrt{1+2b}},\qquad a,b\ge0.
\]
In particular the two time coordinates tend to independent \(\chi^2_1\) variables, also independent of the limiting diameter overshoot. This limit is the same for any measurable diametral-pair selection.

**Scope and priority.** This is about the conditional extreme law, not the open exact evaluation of the planar mean discussed by [McRedmond–Xu (2018)](https://arxiv.org/abs/1707.03725). The marginal tail factor is a specialization of the general Gaussian-field extremal framework [Bai–Dębicki–Liu, Theorem 2.1 and Remark 2.2](https://arxiv.org/pdf/2108.09225#page=4), discussed in §4; the proof below does not use that theorem. Searches for Brownian diameter/range extremal times, Gaussian-field corner maxima, chi fields and Shepp statistics did not locate this explicit two-time conditional law in \(d\ge2\). No separate novelty claim is made for the scalar range's known exact distributions.

## 1. Uniform localization of long chords

Put \(h=r^{-2}\). Cover the possible initial times by intervals \(I_i=[ih,(i+1)h]\cap[0,1]\), and final times by \(J_j=[1-(j+1)h,1-jh]\cap[0,1]\), retaining nonempty cells. If the windows are disjoint in the relevant order, write \(\tau=\inf J_j-\sup I_i\). Every increment in this cell is a common inner Gaussian increment of covariance \(\tau I_d\) plus two end increments. The norm of the inner increment is independent of an upper bound \(U\) on the sum of the two end norms, with \(rU\) dominated by a sum of two unit-time Brownian norm suprema in dimension \(d\). This follows by the independent increments on the three intervals, using Brownian time reversal on the first window. Reflection and a coordinate union bound give a uniform Gaussian tail for \(rU\), in particular \(\mathbb E \exp(2rU)\le C_d\).

If \(\tau\ge1/2\) the windows are not clipped and \(1-\tau=(i+j+2)h\). The elementary chi tail equivalent \(Q_d(x)\sim c_dx^{d-2}e^{-x^2/2}\) follows by integration of the radial density. On \(U\le r/2\) its ratio at \((r-U)/\sqrt\tau\) and \(r\) is at most
\[
 C_d\exp\!\left(-\frac{r^2}2(1/\tau-1)+\frac{rU}{\tau}\right)
 \le C_d e^{-(i+j+2)/2+2rU}.
\]
The omitted \(U>r/2\) probability is \(O_d(e^{-c_dr^4})\). If \(0\le\tau<1/2\), dominate the inner increment norm by an independent \(2^{-1/2}\chi_d\) and apply the same estimate at variance \(1/2\), giving \(O_d(Q_d(r)e^{-r^2/2}+ e^{-c_dr^4})\) per cell. When the windows overlap, all the valid endpoints in the cell belong to a single interval of length at most \(2h\), so the tail is \(O_d(e^{-c_dr^4})\) by a norm-supremum bound there. Cells in reverse order have no nonzero valid increment. There are \(O(r^4)\) cells.

It follows, by summing \(e^{-(i+j)/2}\) over the cells with \(i\ge L-1\) or \(j\ge L-1\), that
\[
 \limsup_{r\to\infty}Q_d(r)^{-1}\Pr\{\text{a chord longer than }r
       \text{ has }s>L/r^2\text{ or }1-t>L/r^2\}\le C_d e^{-cL}.
 \tag{1}
\]
Thus this controls all competing diametral chords, not just a selected one.

## 2. Condition on the endpoint and mix its radial excess

Fix \(L<\infty\). Conditional on \(|B_1|=r+z/r\), rotate the endpoint to the first coordinate axis. Then \(B_t=t(r+z/r)e_1+\beta_t\) with \(\beta\) an independent standard vector Brownian bridge. On \([0,L]^2\) in coordinates \(u=r^2s,\ v=r^2(1-t)\), for each fixed \(z\) the conditional continuous field
\[
 r\big(|B_{1-v/r^2}-B_{u/r^2}|-r\big)
 \ \Longrightarrow\ z+X_1(u)+X_2(v),\qquad X_i(w)=W_i(w)-w,
 \tag{2}
\]
where the \(W_i\) are independent standard scalar Brownian motions. Indeed write \(\beta_t=\widetilde B_t-t\widetilde B_1\). The scaled forward and reversed end increments of \(\widetilde B\) on these disjoint windows are independent standard Brownian segments in law, and their bridge corrections are \(O_P(L/r)\) uniformly. The conditional mean decrement contributes \(-(u+v)(1+z/r^2)\); the transverse differences of the bridge are \(O_P(1/r)\) uniformly for fixed \(L\), and do not contribute in the first-order radial expansion.

The maximum of each \(X_i\) on \([0,L]\) is almost surely unique. For instance, if there are separated maximizing times, two rationally separated closed portions have equal maxima. Conditional on the Brownian history through the first portion and the increments after the beginning of the second, the separating increment has an independent nondegenerate normal distribution, so equality has probability zero. Thus uniform convergence in law in (2) gives convergence of the restricted maximum and of any choice of its two maximizing coordinates, by the unique compact argmax criterion. The exceedance at zero can be passed to the limit for almost every \(z\), since the possible atoms of the sum of the two limiting maxima are countable.

For completeness the integration over \(z\) is uniform in its tails. The radial density of \(z=r(|B_1|-r)\) divided by \(Q_d(r)\) tends to \(e^{-z}\) for every fixed \(z\), and is bounded by \(C_d(1+z_+)^{d-1}e^{-z}\) on its support \(z>-r^2\), from the explicit chi density. For \(z<0\), an exceedance in the local rectangle requires the sum of the two bridge norm suprema multiplied by \(r\) to exceed \(-z\). Those suprema have a uniform Gaussian tail for fixed \(L\): the displayed Brownian representation bounds them by two standard length-\(L\) suprema and \(2L|\widetilde B_1|/r\). Hence the conditional exceedance probability is bounded by \(C_L e^{-c_L z^2}\) for negative \(z\), and by one on the positive side. These bounds justify dominated convergence for exceedance-weighted integrals of every bounded continuous test of the maximizing coordinates, local overshoot and \(z\).

## 3. The infinite-window law and its explicit clocks

Let \(M_i(L)\) and \(A_i(L)\) be the maximum and maximizing time for \(X_i\) up to \(L\). The local limit from §2 is obtained by integrating \(e^{-z}\,dz\) against the field with exceedance \(z+M_1(L)+M_2(L)>0\). Set \(E=z+M_1(L)+M_2(L)\) in this integral. It becomes an independent measure \(e^{-E}\mathbf1_{\{E>0\}}\,dE\) and a weighting of the two independent path laws by \(e^{M_1(L)+M_2(L)}\).

For Brownian motion with drift \(-1\) the global maximum \(M\) is rate-two exponential and is attained at a unique finite time \(A\); finiteness follows from the strong law and uniqueness from the finite-window argument. In particular \(M_i(L)\uparrow M_i\), \(A_i(L)\to A_i\) almost surely in the original path laws, and \(e^{M_1+M_2}\) is integrable with mean four. Taking \(L\to\infty\) in the path integrals is therefore justified by dominated convergence. On the actual diameter exceedance, apart from the event bounded in (1), every global maximizing chord is in the rectangle. Hence the restricted and unrestricted maximum agree there and the global selected maximizing pair is also a valid restricted selection. The unique local limit makes any ambiguity in that selection immaterial. Applying (1) to bounded test functions now gives the stated probability equivalent and the joint law, with each one-sided path tilted by \(e^M/2\).

Here is an elementary computation of its clock. For \(X(t)=W(t)-t\) and the first hitting time \(\tau_x\) of \(x\ge0\),
\[
 \mathbb E[e^{-b\tau_x};\tau_x<\infty]=e^{-(1+\sqrt{1+2b})x},\quad b\ge0 .
\]
This follows by stopping the exponential martingale with positive characteristic root \(1+\sqrt{1+2b}\), first at \(\tau_x\wedge t\) and then as \(t\to\infty\); for \(b=0\) the drift makes \(X(t)\to-\infty\) on unhit paths, and the stopped values are bounded. In particular \(\Pr(M\ge x)=e^{-2x}\). Use a lattice of step \(\eta>0\), putting \(M^\eta=\eta\lfloor M/\eta\rfloor\), \(A^\eta=\tau_{M^\eta}\) (with \(\tau_0=0\)). On the event \(M^\eta=k\eta\), the future maximum after the hit of \(k\eta\) is less than \(\eta\), with fresh probability \(1-e^{-2\eta}\). Therefore the strong Markov property gives
\[
 \mathbb E e^{(1-a)M^\eta-bA^\eta}
 = (1-e^{-2\eta})\sum_{k\ge0} e^{-(a+\sqrt{1+2b})k\eta}.
\]
As \(\eta\to0\), \(M^\eta\to M\) and \(A^\eta\to A\), since the first hitting times lie before the unique finite maximizer and continuity identifies any limit. The integrable \(e^M\) dominates. The geometric sum tends to \(2/(a+\sqrt{1+2b})\), proving the stated transform after division by two for the tilt.

## 4. Comparison with the marginal Gaussian-field theorem

For the scalar field \(\omega\cdot(B_{1-v}-B_u)\), \(\omega\in S^{d-1}\), the maximum-variance stratum is \(u=v=0\), with standard-deviation loss \((u+v)/2+O((u+v)^2)\). Locally the correlation loss is
\[
 \tfrac12\big(|u-u'|+|v-v'|+\|\omega-\omega'\|^2\big)(1+o(1))
\]
uniformly near that stratum, from the exact overlap length of the two Brownian intervals. Thus the two time coordinates are one-sided critical coordinates of exponent one in Bai–Dębicki–Liu's theorem, each with Piterbarg constant \(\mathbb E e^{\sup_{x\ge0}(W_x-x)}=2\), while the smooth angular directions have exponent two. For \(d\ge2\), in a compact ordinary spherical angle chart away from its coordinate singularities, their product of Gaussian-direction constants is the spherical area element times \((2\pi)^{-(d-1)/2}\); multiplying by \(r^{d-1}\Pr(N(0,1)>r)\) and integrating over the sphere gives \(Q_d(r)\) asymptotically. More explicitly one applies their rectangular-chart formulation at \(0\le u,v\le\varepsilon\), discarding the remaining times by (1). Compact spherical coordinate boxes exhaust all but arbitrarily small angular area. For an upper comparison, the direction of the oriented maximizing chord for the lexicographic time selection is uniform conditional on any rotationally invariant diameter event, so a chart of relative area \(p\) accounts for at least fraction \(p\) of its extreme maxima. The lower comparison is simply the angularly restricted supremum, and \(p\uparrow1\) closes it. This recovers the marginal constant \(4\) within that established framework. For \(d=1\), the angular space is the two-point set \(S^0\) and the self-contained argument in §§1–3 applies without charts. The independent-clock and joint overshoot identifications above are additional.