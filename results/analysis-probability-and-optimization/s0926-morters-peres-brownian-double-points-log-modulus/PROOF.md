# Logarithmic drift moduli for double points of four-dimensional Brownian motion

Research draft, 19 December 2026. [Mörters–Peres, *Brownian Motion*, Selected Open Problem 1(d), printed p. 383](https://www.mi.uni-koeln.de/~moerters/book/book.pdf#page=393) asks which continuous deterministic drifts preserve the absence of double points in dimension four. [Peres–Sousi (2012), Theorem 1.6](https://arxiv.org/pdf/1010.2987#page=3) proves absence for every \(1/2\)-Hölder drift and gives rougher-drift examples with double points. The exact window below gives universal protection for certain strictly larger logarithmic moduli and examples at still nearly \(1/2\)-Hölder regularity. **It does not settle the gap between the two displayed exponents.** The Fourier polarity test used below is a direct older additive-Lévy potential-theory application, not claimed as a new theorem. See also [Erraoui–Hakiki](https://arxiv.org/abs/2306.10922) for related one-parameter fractional-Brownian deterministic-drift hitting bounds.

**Theorem.** Let \(B\) be standard Brownian motion in \(\mathbb R^4\) on \([0,1]\), and set \(\omega_p(h)=\sqrt h\,(\log(e/h))^p\), \(0<h\le1\).
* If \(0\le p\le1/8\), then for every deterministic continuous \(f:[0,1]\to\mathbb R^4\) with \(|f(t)-f(s)|\le C\omega_p(|t-s|)\), \(B+f\) has no double points almost surely.
* If \(p>1/4\), then for every \(C>0\) there is such a deterministic \(f\) with modulus constant at most \(C\) for which \(B+f\) almost surely has infinitely many distinct pairs of double times.

The first assertion is for each fixed drift. It is not a simultaneous assertion over drifts that may be chosen after observing Brownian motion.

## 1. Separation of the two clocks and the old energy test

Fix any compact time intervals \(I=[a,b]\), \(J=[c,d]\) with \(b<c\). Use coordinates \(u=b-s\) for \(s\in I\) and \(v=t-c\) for \(t\in J\). Then
\[
  B_t-B_s=X_1(u)+X_2(v)+Z
\]
with two independent standard Brownian motions \(X_1,X_2\) and an independent nondegenerate Gaussian \(Z=B_c-B_b\). For the first arm, use the reversed increments \(B_b-B_{b-u}\). Define \(g(u,v)=f(b-u)-f(c+v)\). Because the density of \(Z\) is strictly positive, the double-time event with \(s\in I,t\in J\) has positive probability if and only if the Lebesgue-translated additive Brownian graph-hitting mass for target \(\{(u,v,g(u,v))\}\) is positive.

Equivalently there must exist a probability \(\mu\) on \([0,b-a]\times[0,d-c]\) with finite energy
\[
 \mathcal E(\mu)=(2\pi)^{-4}\int_{\mathbb R^4} I(\xi)\,d\xi,\qquad
 I(\xi)=E\left|\int e^{i\xi\cdot(X_1(u)+X_2(v)-g(u,v))}\,\mu(du\,dv)\right|^2. \tag{1}
\]
For the equivalence, apply [Khoshnevisan–Xiao (2009), *Harmonic analysis of additive Lévy processes*, Theorems 1.1 and 2.1](https://arxiv.org/pdf/0706.4164#page=8) to the additive field \((u,v,X_1(u)+X_2(v))\) and to the compact graph. For a fixed additive translation of the time coordinates, keep graph times that remain available; the initial segments of the Brownian arms at the resulting deterministic lower time bounds are absorbed by the spatial Lebesgue translation. Hence for both time offsets negative the translated hitting mass is unchanged, and at any other time offsets it is at most that mass, by restriction of admissible times. This justifies passing between positivity for the augmented field and for spatial translation alone. Fourier inversion in each clock variable gives the kernel
\[
   e^{-|u-u'|-|v-v'|}
   \varphi_{\epsilon+|u-u'|+|v-v'|}(g(u,v)-g(u',v'))
\]
in its spatially mollified energy. The time factor is bounded above and below by positive constants on our time rectangle. The unmollified condition is therefore exactly (1); see also the [direct time-unweighted comparison](../s0680-khoshnevisan-xiao-additive-levy-spacetime-capacity/PROOF.md). This argument keeps the full spatial mollification at the diagonal even for singular time laws.

In particular, for centered Gaussian densities \(\varphi_r\) of covariance \(rI_4\), multiplying the integrand in (1) by \(e^{-\epsilon|\xi|^2/2}\) gives the finite nonnegative energy
\[
 \mathcal E_\epsilon(\mu)=
 \iint\varphi_{\epsilon+|u-u'|+|v-v'|}
       (g(u,v)-g(u',v'))\,\mu(du\,dv)\mu(du'\,dv'),                    \tag{2}
\]
which increases to (1) as \(\epsilon\downarrow0\). At each positive \(\epsilon\) the Fourier integral has an integrable Gaussian factor and the integrand before integrating against \(\mu\) has absolute value at most one, so Fourier inversion and Fubini are valid. Formula (1) itself uses a nonnegative integrand.

## 2. Universal absence for \(p\le 1/8\)

Write \(R=|\xi|\), \(\lambda=R^2/2\), and \(\nu_\xi(du\,dv)=e^{-i\xi\cdot g(u,v)}\mu(du\,dv)\). Expanding the second moment in (1) expresses \(I(\xi)\) as the squared covariance norm of \(\nu_\xi\) with kernel \(e^{-\lambda|u-u'|}e^{-\lambda|v-v'|}\). Consequently, for smooth compactly supported test functions \(H_1,H_2\) on \(\mathbb R\),
\[
 \left|\int H_1(u)H_2(v)\,\nu_\xi(du\,dv)\right|^2
 \le I(\xi)\prod_{i=1}^{2}
      \frac{\lambda^2\|H_i\|_2^2+\|H'_i\|_2^2}{2\lambda}.           \tag{3}
\]
Indeed the one-variable Fourier multiplier of \(e^{-\lambda|s|}\) is \(2\lambda/(\lambda^2+\tau^2)\); Fourier Cauchy–Schwarz in the two coordinates and Plancherel give (3). For \(\lambda>0\) the multipliers are integrable, so this also holds for the finite complex measures here.

To make the left side bounded below, approximate the two factors of \(e^{i\xi\cdot g(u,v)}\) separately by mollification in their single time coordinate at scale
\[
 \ell=\kappa R^{-2}(\log R)^{-2p}\qquad (R\ \text{large}).
\]
Extend the time functions constantly outside each arm and multiply the mollified functions by fixed smooth compact cutoffs equal to one on the relevant arm. The modulus bound gives \(R C\omega_p(\ell)\le 1/16\) for all large \(R\) on choosing \(\kappa>0\) sufficiently small. Hence \(H_1H_2\) differs from the inverse phase of \(\nu_\xi\) by at most \(1/4\) everywhere on the time rectangle, so the left side of (3) is bounded below by an absolute positive constant for **every** \(\mu\). The cutoffs give \(\|H_i\|_2\le C'\) and \(\|H'_i\|_2\le C'/\ell\). Each factor on the right of (3) is at most \(C''R^2(\log R)^{4p}\). Therefore \(I(\xi)\ge c' R^{-4}(\log R)^{-8p}\) uniformly in direction and \(\mu\). In spatial dimension four the resulting lower bound for (1) is a positive constant times \(\int^\infty dR/[R(\log R)^{8p}]\), infinite even at \(p=1/8\). The fixed pair of separated intervals thus admits no double times almost surely. A countable cover by rational separated compact interval pairs contains every pair of distinct times in \([0,1]\), including its endpoints, and proves the assertion.

## 3. Bounded tent constructions for \(p>1/4\)

Write \(h_j=2^{-j}\), \(a_j=h_j^{1/2}(1+j)^p\). At each level \(j\ge0\), take the two cell grids of width \(h_j\) on \(\mathbb R\), shifted by \(0\) and \(h_j/2\). On each cell let \(\theta_{j,\tau,k}\) be the triangular tent of height one, supported on that cell and vanishing at its endpoints. Assign independent random coefficient vectors \(U_{j,\tau,k}\), each uniform on \([-1,1]^4\). For any fixed \(A>0\), let
\[
  F_0(t)= A\chi(t)\sum_{j\ge0}a_j
         \sum_{\tau\in\{0,1\}}\sum_k U_{j,\tau,k}\theta_{j,\tau,k}(t),
\]
where \(\chi\) is smooth, vanishes near 0 and 1, and is one on \(I=[1/8,1/4]\) and \(J=[3/4,7/8]\). The sum converges uniformly for every coefficient outcome: at a point at most two tents per scale contribute. Its modulus is bounded deterministically by \(C_p A\omega_p(h)\), using at scale \(j\) the bound \(C a_j\min(1,h/h_j)\) for an increment of length \(h\) and summing the geometric sides of the scale \(h_j\simeq h\). The cutoff changes only that constant.

Take \(\mu\) the uniform probability on the product of those two time arms (reversing the first coordinate as in section 1). For two temporal pairs, let \(h=\max(|s-s'|,|t-t'|)>0\). Select \(j\) with \(h_j\in(h/4,h/2]\), and choose one time from the pair realizing the maximum. In at least one of the two shifted grids that time lies in the middle half of its cell, so its tent has value at least \(1/2\). The other time of the same arm is outside that cell, and all times of the other arm are outside it by separation. Conditional on every other coefficient, the spatial difference \(g(u,v)-g(u',v')\) is a fixed vector plus a scalar multiple of the corresponding \(U_{j,\tau,k}\), its scalar having absolute value at least \(A a_j/2\). It has a conditional density bounded by
\[
 C_A a_j^{-4}\le C_{A,p}h^{-2}(\log(e/h))^{-4p}.
\]
Convolution with any of the Gaussian kernels in (2) does not increase this bound. The set \(h=0\) has zero measure under \(\mu\otimes\mu\). For the other pairs the upper bound is integrable, since the two-clock difference shell has measure \(O(h\,dh)\) and \(4p>1\). Tonelli and monotone convergence applied to (2) give \(E_{F_0}\mathcal E(\mu)<\infty\). Fix one deterministic realization \(f_0\) with this finite energy; section 1 gives a fixed positive probability of a double pair in these two arms for \(B+f_0\).

Finally place scaled copies of \(f_0\) on infinitely many disjoint closed intervals with disjoint interiors, for example \([2^{-k},2^{-k}+2^{-k-2}]\), \(k\ge1\). On one interval \([t_0,t_0+r]\) use \(\sqrt r f_0((t-t_0)/r)\); outside those intervals set the drift to zero. The endpoints have value zero. Scaling gives the same modulus constant within a copy, since \(\log(e r/h)\le\log(e/h)\); across copies bound both values by the modulus relative to the intervening endpoints. The same conclusion holds at the accumulation point 0, and a monotone equivalent of \(\omega_p\) can be used on the bounded initial scales. Choosing \(A>0\) sufficiently small ensures the prescribed global modulus constant. The double-pair tests inside different intervals are independent, depend only on Brownian increments on those intervals, and each has the same positive probability by Brownian scaling. Infinitely many succeed almost surely.
