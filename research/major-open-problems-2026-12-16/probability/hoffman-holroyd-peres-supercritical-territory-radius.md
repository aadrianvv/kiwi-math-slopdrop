# Exponential tail of the supercritical stable-allocation territory radius

Research draft, December 18, 2026.

Let \(\Pi\) be a homogeneous Poisson process of centers in \(\mathbb R^d\), \(d\ge1\), of intensity \(\lambda>0\). Use the stable Gale–Shapley allocation of Lebesgue sites with common finite appetite \(\alpha>0\). Under the Palm process \(\Pi^*=\Pi\cup\{0\}\), write \(R^*\) for the essential supremum of the distances to the origin of sites allocated to the origin.

**Theorem.** If \(\lambda\alpha>1\), there are positive constants \(c,C\), depending only on \(d,\lambda,\alpha\), such that for all sufficiently large \(r\)
\[
 e^{-C r^d}\ \le\ \mathbb P^*(R^*>r)\ \le\ C e^{-c r^d}.
 \tag{1}
\]
In particular \((R^*)^d\) has a finite positive exponential moment. In the ordinary stationary model, the largest territory radius among centers in a cube of side \(L\) is of order \((\log L)^{1/d}\) almost surely as \(L\to\infty\).

This answers [Hoffman–Holroyd–Peres (2009), *Tail Bounds for the Stable Marriage of Poisson and Lebesgue*, Open Problem (iv), p.1298](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/E40F78470F47428338FA40DAD2637E36/S0008414X00004326a.pdf/div-class-title-tail-bounds-for-the-stable-marriage-of-poisson-and-lebesgue-div.pdf#page=20) ([2005 arXiv, p.29](https://arxiv.org/pdf/math/0507324#page=29)). Their theorem concerns the typical *site* displacement in the supercritical model and the typical *center* radius in the subcritical model. A territory can have disconnected far components, so the desired supercritical radius estimate does not follow by applying the site bound to one deterministic point. We extend the capacity-deficit event in their proof at (18) to control all sites in a macroscopic ball at once, and then use Palm comparison. The lower-tail trap is a quantitative version of their high-density-inner-ball/empty-annulus observation (arXiv p.5). [Díaz-Pachón, *A note on large deviations…*, arXiv:0911.1429, Theorems 2.2–2.3](https://arxiv.org/pdf/0911.1429#page=6) studies general random appetites; its supercritical polynomial-moment theorem is for the typical site, and its radius theorem is subcritical. The related percolation theorems do not give (1). No matching supercritical center-radius result was found by targeted searches. We do not claim either critical tail bound or an explicit general formula for the exponential rate.

## 1. A uniform displacement bound in a macroscopic ball

By scaling space by \(\alpha^{-1/d}\) we may assume appetite \(1\) and \(\lambda>1\). Write \(D(x)=|x-\Psi(x)|\) for the ordinary allocation displacement, taking the value \(+\infty\) at unclaimed sites and disregarding the null exceptional set of the stable allocation. Recall that a center covets a site when it is unsated, or when it currently has an allocated site farther away. Stability says that if a center covets \(x\), then \(x\) cannot be allocated farther away than that center, except on the null set.

We prove, uniformly for deterministic \(z\in\mathbb R^d\), that
\[
 \mathbb P\!\left( \operatorname{ess\,sup}_{x\in B(z,r/2)} D(x)>3r/2\right)
       \le C e^{-c r^d}.
 \tag{2}
\]
Use the [decisive-box lemma, Corollary 17 of the same paper, arXiv p.16](https://arxiv.org/pdf/math/0507324#page=16): given \(\eta>0\), there is a fixed cube side \(s\) such that in a cube \(Q\) of side \(s\) the expected volume of sites not determined by the centers in \(Q\) is less than \(\eta s^d\). More precisely we may define \(Y_Q\) from the inside configuration alone: condition on \(\Pi\cap Q\), resample an independent rate-\(\lambda\) exterior, and count the volume of those \(x\in Q\) for which the resulting assignment distribution is not a point mass at a center in \(Q\). This bounded volume is a measurable function of the finite inside configuration, using the conditional kernel and a measurable enumeration of its centers. The stronger decisiveness in Corollary 17 implies its expectation bound: a decisive claimed site is assigned to the same center under independent exterior sampling; that center must lie in \(Q\), since an exterior deterministic location is almost surely not a Poisson point. A.e. sites are claimed at this intensity. Also, by the conditional kernel and Fubini, for almost every realization a.e. site in \(Q\) not counted by \(Y_Q\) is assigned inside \(Q\) in the actual allocation. Thus \(Y_Q\)'s on disjoint cubes are independent. We use these properties for finite, then countably many deterministic cube families only.

Let \(v=|B(z,r)|=\omega_d r^d\) and choose
\[
 0<\epsilon\le\min\{1/4,(\lambda-1)/8\},\qquad
 \eta=\epsilon/3^d .
\]
Tile space by cubes of the fixed side \(s=s(\eta)\) and take those wholly lying in \(B(z,3r)\setminus B(z,r)\). Their uncovered shell remainder has volume \(O_d(sr^{d-1})\le\epsilon v\) for sufficiently large \(r\), uniformly in \(z\). The mean of the sum of their \(Y_Q\)'s is at most \(\eta 3^d v=\epsilon v\). They are independent and bounded by \(s^d\); the number of cubes is at most \(3^d v/s^d\). Hoeffding's bound therefore gives
\[
 \mathbb P\!\left(\sum_Q Y_Q>2\epsilon v\right)
      \le \exp[-2\epsilon^2 v/(3^d s^d)]
\]
when there are any such cubes; otherwise failure is impossible. The Poisson lower-tail bound also gives \(\mathbb P(\Pi(B(z,r))<(\lambda-\epsilon)v)\le e^{-c_0 v}\) for \(c_0>0\), because its mean is \(\lambda v\).

Outside these two exceptional events, the volume of sites in \(B(z,3r)\) assigned to centers in \(B(z,r)\) is at most
\[
 v+\sum_Q Y_Q+\epsilon v\ \le\ (1+3\epsilon)v
    \ <\ (\lambda-\epsilon)v\ \le\ \Pi(B(z,r)).
\]
Here the inner ball contributes at most \(v\), and each decisive shell site is assigned to its own cube, not into the inner ball. The strict inequality follows from \(4\epsilon<\lambda-1\). Therefore there exists \(\xi\in\Pi\cap B(z,r)\) with territory volume inside \(B(z,3r)\) less than its appetite \(1\). It is unsated, or has a site outside \(B(z,3r)\) at distance at least \(2r\) from \(\xi\). Either way it covets every \(x\in B(z,r/2)\), whose distance to \(\xi\) is \(<3r/2\). Stability gives (2), with the exponential exceptional probability just proved. This uses the strict supercritical cushion with outer radius \(3r\), not an extrapolation from pointwise probabilities.

## 2. Palm comparison and the far shells

Couple \(\Pi\) and \(\Pi^*\) by adding the origin. By the [monotonicity proposition of Hoffman–Holroyd–Peres (2006), Proposition 21(i)](https://arxiv.org/pdf/math/0505668#page=21) for the site-optimal Gale–Shapley versions,
\[
    D^*(x)\le D(x)\qquad\text{for Lebesgue-a.e. }x,\ \text{almost surely}.
\]
We use a.e. uniqueness of the stable allocation. It carries over to the Palm process by Mecke: in every bounded observation region the ordinary expected number of centers in configurations where a.e. uniqueness fails is zero. The Palm law is the Poisson insertion law. In particular an a.e. site with \(D(x)<|x|\) cannot be assigned to the inserted origin, regardless of how other sites and centers are rearranged.

For \(j\ge0\) let \(t_j=2^j r\), and cover the shell \(t_j\le |x|<2t_j\) by a dimension-only number of deterministic balls of radius \(t_j/8\). Apply (2) with parameter \(t_j/4\) to each ball. Off their union of failures, \(D(x)\le3t_j/8<|x|\) a.e. in that shell. Countably many shells suffice, and the union of their exceptional null sets is null. Thus
\[
 \mathbb P^*(R^*>r)\ \le\ C_d\sum_{j\ge0} C e^{-c(t_j/4)^d}
     \ \le\ C' e^{-c' r^d}\qquad(r\ge1).
\]
No independence between different shell failures is needed. The use of the essential supremum is exactly the radius convention in the problem. For a canonical open territory its ordinary and essential suprema coincide, since every point in it has an open neighborhood in the territory. Scaling back gives the upper bound of (1) in the stated parameters, and tail integration gives \(\mathbb E^*\exp[\tilde c(R^*)^d]<\infty\) for any sufficiently small \(\tilde c>0\).

## 3. A local lower trap and the spatial maximum

Still using appetite \(1\), require \(\Pi(B(z,r))>|B(z,6r)|\) and no centers in \(B(z,9r)\setminus B(z,r)\). By the positive Poisson mass at the least integer strictly greater than \(|B(z,6r)|\), and the independent shell void probability, this event has probability at least \(e^{-C_1r^d}\) for large \(r\). For example \(k!\le k^k\) in the exact Poisson probability already gives this estimate, since both \(k\) and the inner mean are between positive constant multiples of \(r^d\). The inequality on total inner appetite forces one inner center to have allocated volume less than 1 inside \(B(z,6r)\). As before this center covets every site in \(B(z,3r)\) (each is at distance at most \(4r\), versus distance at least \(5r\) to any site outside \(B(z,6r)\)). All centers outside the inner ball are now at distance at least \(6r\) from those sites. Consequently a.e. site in \(B(z,3r)\) is allocated to an inner center, and sites in \(B(z,3r)\setminus \overline{B(z,2r)}\) have distance \(>r\) to every inner center. Thus some center in \(B(z,r)\) has territory radius \(>r\), by positive volume and the finite number of inner centers. This conclusion holds irrespective of the centers outside \(B(z,9r)\).

By the Mecke formula, the expected count of centers in \(B(z,r)\) with radius \(>r\) is \(\lambda\omega_d r^d\mathbb P^*(R^*>r)\); it is at least the probability of this trap. Absorb the polynomial factor into the exponential to obtain the lower bound of (1). To bound the spatial maximum below, pack \(c_d(L/r)^d\) disjoint balls \(B(z,9r)\) into the observation cube, for \(r=o(L)\). The traps are independent, and their inner centers all lie inside the cube. At \(r=b(\log L)^{1/d}\) with fixed sufficiently small \(b>0\) the probability of no trap is at most \(\exp[-L^\gamma]\) for some \(\gamma>0\) and all large \(L\). For an upper bound, the expected count of centers in the observation cube with radius \(>B(\log L)^{1/d}\) is at most \(\lambda L^d C e^{-c B^d\log L}\) by Mecke and (1), summable in integer \(L\) for a fixed sufficiently large \(B\). Borel–Cantelli and monotonicity between integer sides in a nested family of cubes prove the stated almost-sure order for the maximum.
