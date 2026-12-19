# The Strassen limit set for anisotropic walks with unequal half-line means

Research manuscript, 19 December 2026 UTC.

We answer [Csáki–Földes, *Some Open Questions About the Anisotropic Random Walks* (2024), §6, Question 13](https://pmc.ncbi.nlm.nih.gov/articles/PMC11675976/#sec6-entropy-26-01082), under the unequal-mean counterparts of the strong-approximation hypotheses used there. The exact original question asks for the analogue of Theorem 17 when the two means differ. The new ingredient is the behavior of the random clock on the zero set of a limiting vertical path; applying a continuous mapping argument without treating that zero set would not suffice.

Let \(C=(C_1,C_2)\) start at the origin on \(\mathbb Z^2\), with transition probabilities \(p_j\) to each vertical neighbor and \(1/2-p_j\) to each horizontal neighbor in row \(j\), where \(0<p_j\le1/2\). Suppose
\[
 \frac1n\sum_{j=1}^n\frac1{2p_{\pm j}}
       =\gamma_\pm+o(n^{-\eta}),\quad
 1/2<\eta\le1,\quad 1\le\gamma_\pm<\infty,\quad
 \Gamma:=\max(\gamma_+,\gamma_-)>1.                              \tag{1}
\]
In particular one of the means is permitted to equal one. Set
\[
 \gamma(z)=
 \begin{cases}
  \gamma_+&z>0,\\ \gamma_-&z<0,\\ \Gamma&z=0,
 \end{cases}
 \qquad a(z)=1-\frac1{\gamma(z)} .
\]
Then the linearly interpolated paths
\[
 \frac{(C_1(nt),C_2(nt))_{0\le t\le1}}{\sqrt{2n\log\log n}}
\]
are almost surely relatively compact in uniform topology. Their almost-sure cluster set is exactly
\[
 \mathcal S=\left\{(x,y): x(0)=y(0)=0,\ x,y\ {\rm AC},\
    \int_0^1\left[\frac{\dot x(t)^2}{a(y(t))}
                  +\gamma(y(t))\dot y(t)^2\right]\,dt\le1\right\}. \tag{2}
\]
The convention is \(0^2/0=0\) and \(b^2/0=+\infty\) for \(b\ne0\). Thus the horizontal direction on the interface can use the more mobile side, not the side dictated by an arbitrary convention for the sign of zero. The vertical derivative of an absolutely continuous \(y\) vanishes almost everywhere on \(y=0\).

**Endpoint set.** Put \(A=1-1/\Gamma\). An endpoint \((u,v)\) with \(v=0\) is allowed iff \(|u|\le\sqrt A\). If \(v\ne0\), let \(i={\rm sign}(v)\), \(a_i=1-1/\gamma_i\), and \(z=\sqrt{\gamma_i}|v|\). The condition is \(d_i(u,z)\le1\), where
\[
 d_i(u,z)=\inf_{r\in\mathbb R}
             \left[\,|r|/\sqrt A+\sqrt{(u-r)^2/a_i+z^2}\,\right].   \tag{3}
\]
If \(a_i=A\), this is \(\sqrt{u^2/A+z^2}\). If \(0<a_i<A\), it is \(\sqrt{u^2/a_i+z^2}\) for \(|u|\le a_i z/\sqrt{A-a_i}\), and \(|u|/\sqrt A+z\sqrt{1-a_i/A}\) otherwise. If \(a_i=0\), it is \(|u|/\sqrt A+z\). In particular the half-plane/half-comb walk has an upper half ellipse and a lower triangle. Equal means recover the old ellipse and usual functional ellipsoid.

**Inputs and scope.** We use the two-coordinate strong approximation of [Csáki–Földes, JTP 35 (2022), Theorem 1.1 and (1.1)](https://arxiv.org/pdf/2108.09854#page=4), with its [published correction to the coefficients of the clock](https://doi.org/10.1007/s10959-022-01213-w). The earlier result states a strong approximation and the individual-coordinate limsup/liminf values (their Corollary A), not the unequal-mean joint cluster set. [Csáki–Csörgő–Földes (2018), Theorem 2 and its Strassen corollary](https://www.math.csi.cuny.edu/~foldes/pdf/92.pdf#page=11) treat one common mean. The two sides can be swapped by vertical reflection; the equal-mean input is Theorem A of the 2022 paper. We retain (1) and do not assert this conclusion under two bare Cesàro limits with no rate.

## 1. Input paths and the upper bound

On the probability space of the strong approximation, let \(W_1,W_2\) be independent standard Brownian motions. Define
\[
 G(s)=\int_0^s
       [\,\gamma_+{\bf1}_{\{W_2(r)\ge0\}}+\gamma_-{\bf1}_{\{W_2(r)<0\}}\,]\,dr.
\]
The walk is approximated almost surely at integer time \(m\) by
\[
       (W_1(m-G^{-1}(m)),\,W_2(G^{-1}(m)))
\]
with error \(O(m^{5/8-\eta/4+\epsilon})\), for arbitrarily small \(\epsilon>0\). Choose \(\epsilon\) so the exponent is strictly below \(1/2\). The supremum over integers \(0\le m\le n\) is then \(o(\sqrt{n\log\log n})\). Both clocks are nondecreasing and 1-Lipschitz in physical time; Brownian oscillations over intervals of length at most one with endpoints in \([0,n]\) are \(O(\sqrt{\log n})\) almost surely (reflection bound, a union over consecutive intervals, then Borel–Cantelli). Hence the normalized continuous Brownian pair and the interpolated walk have the same uniform cluster set.

Write \(w_{i,n}(s)=W_i(ns)/\sqrt{2n\log\log n}\), \(g_n(s)=G(ns)/n\) on \([0,1]\). The two-dimensional Strassen theorem says that almost surely the pairs \((w_{1,n},w_{2,n})\) are relatively compact with exactly the common cluster set \(\{(f_1,f_2): f_i(0)=0,\ \sum_i\int_0^1\dot f_i^2\le1\}\) of absolutely continuous paths. The clocks \(g_n\) are uniformly bi-Lipschitz, with slopes between \(\min\gamma_i\) and \(\Gamma\), and \(g_n(1)\ge1\). Along any subsequence extract a further one with \(w_{i,n}\to f_i\) and \(g_n\to g\) uniformly. If \(f_2(s)\ne0\), its sign is locally constant and agrees with \(w_{2,n}\) in a neighborhood for all sufficiently large \(n\), so \(\dot g=\gamma_{{\rm sign}(f_2)}\) there. On the zero set its derivative still lies between the same two global bounds. Inverses converge uniformly on \([0,1]\) by the common lower slope bound. Thus all path limits have the form
\[
       x=f_1\circ h,\qquad y=f_2\circ v,\qquad
       v=g^{-1},\qquad h(t)=t-v(t).                               \tag{4}
\]
The same argument proves relative compactness. Both \(v,h\) are nondecreasing Lipschitz and \(v\) is bi-Lipschitz. For an absolutely continuous \(f\) with square-integrable derivative and a nondecreasing Lipschitz clock \(r\) starting at 0, \(f(r(t))\) is absolutely continuous, with derivative \(\dot f(r(t))\dot r(t)\) almost everywhere. One may see this directly by substituting in \(\int_0^{r(t)}\dot f(s)\,ds\); the substitution holds even on flat intervals. With the convention in (2) its squared derivative divided by \(\dot r\) integrates to \(\int_0^{r(1)}|\dot f(s)|^2\,ds\).

On \(y\ne0\), one has \(\dot v=1/\gamma(y)\) and \(\dot h=a(y)\) almost everywhere by the inverse derivative rule. On \(y=0\), \(\dot y=0\) almost everywhere and \(\dot h\le A\). Consequently the integral in (2) is bounded by the sum of input energies from (4). This proves the upper inclusion.

## 2. Attainment: how to realize the fastest interface rate

Let \((x,y)\) satisfy (2). Initially suppose its energy is strictly below one. Define
\[
       v(t)=\int_0^t\gamma(y(s))^{-1}\,ds,\qquad h(t)=t-v(t).
\]
Here \(v\) is bi-Lipschitz and \(h'=a(y)\) may vanish on a set of positive measure. We can find absolutely continuous inputs \(f_1,f_2\) obeying (4) and input energy at most the energy in (2). For \(f_2\), compose \(y\) with \(v^{-1}\) and extend constantly after \(v(1)\). For \(f_1\), the precise factorization even for a nonstrict clock is as follows. Push the signed measure \(\dot x(t)\,dt\) forward by \(h\) to \([0,h(1)]\). For test functions \(F\), Cauchy–Schwarz bounds its pairing by
\[
 \left(\int_0^1\dot x^2/\dot h\right)^{1/2}
 \left(\int_0^1 F(h(t))^2 \dot h(t)\,dt\right)^{1/2}
 =
 \left(\int_0^1\dot x^2/\dot h\right)^{1/2}
             \|F\|_{L^2([0,h(1)])}.
\]
It has an \(L^2\) density \(\psi\). Take \(f_1(s)=\int_0^s\psi(q)dq\), then extend constantly. Because \(\dot x=0\) almost everywhere on \(\dot h=0\), a flat fiber at an integration endpoint carries no signed mass. This proves \(f_1(h(t))=x(t)\), including when \(h(1)=0\), and proves the energy bound.

Choose \(\sigma\in\{+1,-1\}\) indexing a side with mean \(\Gamma\), and set \(f_2^{(\epsilon)}(s)=f_2(s)+\epsilon\sigma s\), retaining \(f_1\). For sufficiently small positive \(\epsilon\), the pair has energy below one. For almost every \(\epsilon\) its second coordinate has a null zero set: at each \(s>0\) at most one value of \(\epsilon\) can give zero there, so apply Fubini. For each such fixed \(\epsilon\), choose a Strassen subsequence converging uniformly to \((f_1,f_2^{(\epsilon)})\). Its sign-clock integrands converge almost everywhere, and boundedness makes the clocks converge uniformly to the corresponding sign clock of \(f_2^{(\epsilon)}\); inverses and composed paths converge as above. This yields actual subsequential limits of the normalized walk.

As \(\epsilon\downarrow0\) through those values, the signs converge to that of \(f_2\) off zero and to \(\sigma\) at its zeros except at time zero. By dominated convergence the limiting clock derivative is \(\gamma(f_2(s))\), including \(\Gamma\) at zeros. On \([0,v(1)]\) this clock equals \(v^{-1}\): both start at zero and the inverse derivative is \((v^{-1})'(s)=\gamma(y(v^{-1}(s)))=\gamma(f_2(s))\) almost everywhere. Therefore the output limits converge uniformly to \((x,y)\). The cluster set of a relatively compact sequence is closed. If the desired energy equals one, first multiply both coordinates by \(1-\delta\); signs and zero sets are unchanged and energy scales by \((1-\delta)^2\). Closing again proves (2).

## 3. Endpoint computation

Use the length obtained by integrating the square root of the integrand in (2). It is at most the square root of the energy by Cauchy–Schwarz. Any path ending off the axis has a last time at vertical height zero. If its horizontal coordinate then is \(r\), the prefix length is at least \(|r|/\sqrt A\), since \(A\) is the maximum horizontal variance parameter. The suffix stays on side \(i\) and its length is at least the constant anisotropic norm of the net displacement, the square root in (3). For \(a_i=0\), a finite-length suffix must preserve the horizontal coordinate. For an endpoint on the axis, the prefix inequality alone is sharp.

Conversely, a horizontal segment on the axis to \(r\) and then a straight segment to the endpoint have exactly the length in (3). Parametrize both with a common constant metric speed across unit time, omitting a zero-length segment; the energy is the square of the total length. The infimum in (3) is attained. For \(u\ge0\) with \(a_i>0\), one can restrict to \(0\le r\le u\) (moving an outside \(r\) to the nearest endpoint of this interval decreases the cost). Writing \(w=u-r\), minimizing \(\sqrt{w^2/a_i+z^2}-w/\sqrt A\) gives \(w=u\) if \(a_i=A\), and \(w=\min(u,a_i z/\sqrt{A-a_i})\) if \(a_i<A\). Symmetry in \(u\) gives the displayed formula in all cases. Functional cluster convergence implies the stated endpoint set by evaluation at time 1.
