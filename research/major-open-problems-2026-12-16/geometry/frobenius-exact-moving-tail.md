# The exact moving Frobenius tail between the limit law and the finite-size edge

Research draft, December 18, 2026. Companion to the [uniform product-normalized upper theorem](frobenius-uniform-product-tail-conjecture.md) and the [uniform lower theorem](frobenius-uniform-lower-tail.md). Those two-sided order estimates reach \(R\) of order \(T^{1-1/d}\). This manuscript gives an exact leading coefficient throughout the open intermediate range, not at the endpoint-ratio scale itself.

Let \(d\ge2\), let \(\mathcal D\subset\mathbb R_{\ge0}^{d+1}\) be bounded Jordan measurable with nonempty interior, and choose a primitive positive integer tuple \(a=(a_1,\ldots,a_d,m)\) uniformly in \(T\mathcal D\). Set \(P=(m\prod_i a_i)^{1/d}\), \(g\) its Frobenius number, and \(f=g+m+\sum_i a_i\), as in [Strömbergsson 2012](https://www.impan.pl/shop/publication/transaction/download/product/83645#page=3). Then for **every** sequence \(R=R(T)\) such that
\[
 R\longrightarrow\infty,\qquad R/T^{\,1-1/d}\longrightarrow0,
\]
we have
\[
 \boxed{\displaystyle
   \mathbb P(f/P>R)\ \sim\ \mathbb P(g/P>R)\ \sim\
      \frac{d+1}{2\zeta(d)}\,R^{-d}.}                                             \tag{1}
\]
The region may reach any coordinate face. The same argument gives a conditional shape of the gaps in this moving regime: on \(g/P>R\), the finite measures
\[
 \frac{1}{g}\sum_{j\notin\langle a_1,\ldots,a_d,m\rangle}\delta_{j/g}
\]
converge weakly in probability to \((1-t)\mathbf 1_{0<t<1}\,dt\). In particular the genus divided by the Frobenius number tends to \(1/2\) under this conditioning. The exact constant in (1) is already Strömbergsson's Theorem 2 **after** taking the coefficient limit at fixed threshold. Here both parameters move over their full intermediate scales. His discussion after that theorem explicitly separates the uniform two-parameter problem. Han Li's [effective fixed-threshold theorem](https://doi.org/10.1112/S0010437X14007866) and [El-Baz–Lee–Strömbergsson’s fixed-denominator effective horosphere work](https://arxiv.org/abs/2212.07408) are strong antecedents; we use no effective equidistribution on a lattice space.

## 1. Counting all short-dual incidences in arithmetic coordinates

Put \(H=T^{1-1/d}/R\), so \(H\to\infty\) and \(H=O(T^{1-1/d})\). Use
\[
 z=m/T,\quad u=a_{1:d}/m,\quad v=b/H,\qquad
 \mathcal M(a)=m\mathbb Z^d+\mathbb Z a_{1:d}.
\]
Here \(b\) is a nonzero vector in \(\mathcal M(a)\). We count signed \(b\), and never identify primitive vectors in \(\mathcal M(a)\) with ordinary primitive integer vectors. The all-incidences assertion on \((0,\infty)^{d+1}\times\mathbb R^d\) is the vague limit
\[
 \frac{1}{H^d T^2}\sum_{a\ {\rm primitive}}\ 
       \sum_{b\in\mathcal M(a)\setminus\{0\}}\delta_{(z,u,v)}
 \ \longrightarrow\
 \frac{1}{\zeta(d+1)}\,z\,dz\,du\,dv.                                               \tag{2}
\]
This counts all positive integer tuples before restricting to \(\mathcal D\). We prove (2) on fixed boxes \(z\in I\Subset(0,\infty)\), \(u\in J\Subset(0,\infty)^d\), \(v\in V\) bounded rectangular. Box convergence and the resulting compact mass bounds give the vague limit.

For primitive \(a\), \(b\equiv t a_{1:d}\bmod m\) determines \(t\bmod m\) uniquely: an integer linear combination of \(m,a_i\) is 1. Let \(h=\gcd(t,m)\), with \(h=m\) for \(t=0\), and \(\ell=m/h\). Then \(b=hq\) with \(q\in(H/h)V\) nonzero, and \(a_{1:d}\equiv s q\bmod \ell\) for a unit \(s\bmod\ell\) (for \(\ell=1\) there is just the trivial residue). Primitivity forces \(\gcd(q_1,\ldots,q_d,\ell)=1\). Conversely, for these \(q,s,h\), such \(a\) gives exactly the desired incidence if primitive. Indeed \(t=h s^{-1}\bmod m\) yields the congruence.

Fix a cutoff \(L_0\) on \(h\), temporarily. Then \(\ell\asymp T\) and \(H/h\to\infty\). Write \(D_j=\prod_{p\mid j}(1-p^{-d})\). Uniformly for \(h\le L_0\) and the relevant \(\ell\), the number of eligible \(q\)'s is
\[
 (H/h)^d\, |V|\,D_\ell +o_{L_0}(H^d).
\]
Proof: use Möbius inversion for the common divisibility by \(r\mid\ell\), truncate \(r\le B\), and count by ordinary dilated boxes for each fixed \(r\). For \(r>B\) the number of nonzero vectors all divisible by \(r\) in the box is at most \(C_V (H/(hr))^d\): if \(r\) exceeds the maximal coordinate radius there are none, and otherwise the usual box count with zeros included has this bound up to a fixed constant. Thus the omitted part is bounded by the convergent \(d\)-power series tail, uniformly; take \(B\to\infty\) after \(T\).

The phases \(s q/\ell\bmod1\) averaged over these \(q\)'s and units \(s\) are uniform on the torus. In the unnormalized form needed here, replacing any fixed bounded Riemann-integrable phase test \(G\) by its mean makes \(o_{L_0,G}(H^d\varphi(\ell))\) error. For a fixed nonzero Fourier frequency \(k\), only \(O_{k,V}(H^{d-1})\) vectors have \(k\cdot q=0\); the others have \(0<|k\cdot q|\le C_kH\). The unit average at such a vector is \(c_\ell(k\cdot q)/\varphi(\ell)\) with \(|c_\ell(w)|\le(\ell,w)\le |w|\). Using \(\varphi(\ell)\gg_\eta\ell^{1-\eta}\) for \(0<\eta<1/d\) gives a uniform \(o(1)\) bound since \(H=O(T^{1-1/d})\). The Ramanujan identity and totient estimate are the elementary ones in the lower companion. Trigonometric approximation proves the test claim; for Riemann-integrable tests use bounded continuous upper and lower integrals apart from arbitrarily small neighborhoods of their discontinuity sets, or continuous envelopes followed by polynomial approximation for the finite lift tests below.

Primitivity at primes dividing \(\ell\) is automatic once \(q\) is primitive modulo \(\ell\). At primes dividing \(h\) but not \(\ell\), enforce primitivity by inclusion-exclusion. For a squarefree \(e\) from these primes, require \(a_{1:d}=e c\). Replacing \(s\) by \(e^{-1}s\bmod\ell\) permutes the units. The vector \(c/\ell\) lies in \((h/e)J\), so at phase \(s q/\ell\bmod1\) the multiplicity is the number of integer translates of this point in \((h/e)J\). This is a fixed bounded Riemann-integrable periodic test with mean \((h/e)^d|J|\). The Fourier result therefore gives incidence count, at fixed \(m,h\le L_0\),
\[
 H^d\varphi(m/h)\,|J|\,|V|\,D_m+o_{L_0}(H^d\varphi(m/h)),                         \tag{3}
\]
since \(D_\ell\sum_{e}\mu(e)e^{-d}=D_m\). Over \(m\asymp T\), \(h\le L_0\), the errors sum to \(o_{L_0}(H^d T^2)\).

The large-divisor truncation is uniform. If \(h>L_0\), ignore primality altogether. There are \(O_V((H/h)^d)\) choices of nonzero \(q\), \(O(\varphi(\ell))\) units, and \(O_J(h^d)\) lifts. Thus the contribution summed over \(m\in T I\) is
\[
 O_{I,J,V,d}\left(H^d\sum_{h>L_0}\sum_{\ell\le C_I T/h}\varphi(\ell)\right)
       =O_{I,J,V,d}(H^dT^2/L_0).                                                  \tag{4}
\]
This estimate includes \(\ell=1\) and is also valid for a smaller scale \(H'>0\) replacing \(H\), with the nonzero convention as in the box argument. Without the restriction on \(h\) the same proof gives \(O((H')^d T^2)\).

In the main sum of (3), \(\sum_{h\mid m}\varphi(m/h)=m\); inserting the omitted terms costs \(O(H^dT^2/L_0)\) by the same sum. Finally
\[
 T^{-2}\sum_{m/T\in I}m D_m
       \longrightarrow \frac{1}{\zeta(d+1)}\int_I z\,dz .
\]
Indeed expand \(D_m=\sum_{r\mid m}\mu(r)r^{-d}\). Each fixed \(r\) contributes the Riemann sum with additional factor \(r^{-1}\), and the tail is dominated by \(\sum_r r^{-d-1}\) using \(\sum_{m/T\in I,\ r\mid m}m\ll_I T^2/r\). Letting \(L_0\to\infty\) proves (2).

## 2. Primitive normals, the width event, and two-normal exclusion

Let \(L_a=P^{-1}\operatorname{diag}(a_i)\Lambda\) be the unimodular lattice of the upper note, with \(\Lambda=\{x:a_{1:d}\cdot x=0\bmod m\}\). Its dual vectors are
\[
 y=(P/m)\operatorname{diag}(a_i)^{-1} b,\qquad b\in\mathcal M(a).
\]
This bijection preserves primitivity **within the lattices**. To restrict (2) to primitive \(b\in\mathcal M(a)\), apply the ordinary Möbius sum over positive integer divisors in the lattice itself: for a compact test \(\phi(z,u,v)\), the primitive sum is the sum over \(j\ge1\) of \(\mu(j)\) times the all-vector sum with test \(\phi(z,u,jv)\). This is the usual divisor identity after writing each nonzero vector in any lattice basis, independent of the chosen basis. For fixed \(j\), (2) applies; the compact bound after (4) with \(H'=H/j\) dominates the absolute tail by \(O(\sum_{j>L_0}j^{-d})\) after dividing by \(H^d T^2\). Hence the primitive limit has additional factor \(1/\zeta(d)\).

In the variables \(x=a/T=(zu,z)\) and \(w=R y\), this limiting measure is exactly
\[
 \frac{1}{\zeta(d+1)\zeta(d)}\,dx\,dw.                                              \tag{5}
\]
To see all Jacobians, write \(p=(z^{d+1}\prod_i u_i)^{1/d}\). Then \(w_i=p v_i/(z^2u_i)\), whose linear determinant in \(v\) is \(z^{1-d}\), while \(dx=z^d\,du\,dz\). Thus \(z\,dz\,du\,dv=dx\,dw\). Compact boxes in \(x\) bounded away from the coordinate boundary correspond to compact \(u,z\) ranges in (2), so ordinary continuous pushforward applies locally. Since \(H^d T^2=T^{d+1}R^{-d}\), dividing by the number of sampled primitive tuples gives the corresponding expectation to relative precision \(o(R^{-d})\) on such a region. The standard primitive count has leading coefficient \(|\mathcal D|/\zeta(d+1)\).

We now exclude two independent short normals at this scale. On any comparable region, both \(\|y\|\le C/R\) and its \(b\) bound imply \(|b|\le C' H\). Discard all incidences with \(h>L_0\); their probability is \(O(R^{-d}/L_0)\) by (4). For the remaining pairs, with \(h,h'\le L_0\), let \(\ell_0=m/\operatorname{lcm}(h,h')\asymp_{L_0}T\). The vectors \(q=b/h\) and \(q'=b'/h'\) are unit multiples of \(a_{1:d}\) modulo \(\ell_0\), so \(q'=s q\bmod\ell_0\) for some unit \(s\). If the normals are not parallel, the two-dimensional determinant lattice
\(\{(r,t)\in\mathbb Z^2:t=s r\bmod\ell_0\}\) contains two independent coordinate pairs in the square \([-C'H,C'H]^2\). Its shortest-vector row-spacing argument (as in the lower theorem) then gives \(O(H^2/\ell_0)\) lattice points in the square: both spacings are \(O(H)\) by the existence of independent vectors there. There are \(O(\ell_0)\) choices of \(s\). For each \(q,q'\) counted this way there are \(O_{L_0}(\ell_0)\) possible \(a_{1:d}\), by the choice of its unit modulo \(\ell_0\) and boundedly many lifts in each coordinate since \(m/\ell_0\le L_0^2\). Thus the total pair count for each fixed \(m,h,h'\) is \(O_{L_0}(H^{2d}/\ell_0^{d-2})\). Summing and normalizing by the sample size gives \(O_{L_0}(R^{-2d})\), and letting \(L_0\to\infty\) after \(T\) gives
\[
 \mathbb P(\text{two independent normals of length }\le C/R)=o(R^{-d})              \tag{6}
\]
on the comparable region. The same estimate bounds the factorial moment when \(h,h'\le L_0\); to compare probability to *mean*, take that truncated count first and use (4) for the discarded **first moment**.

Write \(B_*= (\Delta_d-\Delta_d)^\circ\); then \(R\,w_{\Delta_d}(y)\le1\) means precisely \(R y\in B_*\), where the width is extended homogeneously to all \(y\). The expectation from (5) of the number of unoriented primitive normal pairs \(\{\pm y\}\) with \(R y\in \lambda B_*\) in the comparable sample is
\[
 \frac{|\lambda B_*|}{2\zeta(d)} R^{-d}+o(R^{-d})                                  \tag{7}
\]
for each fixed \(\lambda>0\). The primitive denominator cancels \(\zeta(d+1)^{-1}\); boundaries cause no error since the limiting measure in (5) is absolutely continuous. Distinct unoriented primitive normal pairs are nonparallel. The truncated factorial-moment estimate in (6), together with (4) on means, now upgrades (7) to the same formula for the probability that at least one pair exists. In particular this is a genuine moving cusp count rather than a substitution of moving parameters in a fixed-threshold weak limit.

## 3. From a short width to the true covering radius

The covering identity says \(f/P=\rho_{\Delta_d,L_a}\). A primitive \(y\ne0\) gives parallel lattice layers with separation \(1/\|y\|\) and direction \(y/\|y\|\); hence \(\rho\ge1/w_{\Delta_d}(y)\). For the other direction take a shortest nonzero Euclidean dual vector \(y\), necessarily primitive. With \(L_0=L_a\cap y^\perp\), let \(\lambda_2=\lambda_2(L_a^*)\). An element of the transverse dual, if nonzero, lifts to a vector independent of \(y\), by the projection identity in the upper proof. Reduce the lift by multiples of \(y\) to make its normal component at most \(\|y\|/2\). Its full length is at least \(\lambda_2\), and \(\|y\|\le\lambda_2\), so its transverse norm is at least \(\sqrt3\,\lambda_2/2\). Consequently \(\operatorname{covrad}_2(L_0)\ll_d1/\lambda_2\) by the same elementary transference proof.

The deterministic erosion argument in [the random lattice distance-law companion, §1](random-lattice-distance-law-tail.md) gives the stronger quantile comparison, with \(q=1/w_{\Delta_d}(y)\), and in particular
\[
 q\le\rho\le q+C_d/\lambda_2,\qquad
 W_\infty(\operatorname{Law}(D_{\Delta_d,L_a}/\rho),\mathsf U_1)
       \le \min(1,C_d/(\lambda_2\rho)).                                           \tag{8}
\]
For clarity, the erosion argument uses a fixed ball \(b+rB_2\subset\Delta_d\) and \(\varepsilon=\operatorname{covrad}_2(L_0)/r\). The projection onto the normal circle gives CDF upper bound \(\min(t/q,1)\); the projections of the centers in \((t-\varepsilon)\Delta_d+\varepsilon b\) give CDF lower bound \(\min((t-\varepsilon)_+/q,1)\) because each available slice contains a transverse ball large enough to meet its lattice layer. Quantile comparison proves (8).

If \(\rho>R\), transference gives \(\|y\|\le C_d/R\). If additionally there is no primitive normal with \(R w_{\Delta_d}(y')\le1+\delta\), then \(q\le R/(1+\delta)\) for the chosen shortest \(y\), and (8) implies \(\lambda_2\le C_{d,\delta}/R\). This has probability \(o(R^{-d})\) by (6). Conversely, a normal with \(R w_{\Delta_d}(y')<1\) implies \(\rho>R\). Therefore (7) at \(\lambda=1\) and \(\lambda=1+\delta\), followed by \(\delta\downarrow0\), gives (1) in a comparable region. The volume identity \(|B_*|=d+1\) is [Strömbergsson's Lemma 6](https://arxiv.org/pdf/1104.0108#page=11). Replacing \(f\) by \(g\) in a comparable region changes \(f/P\) by \(O(T^{-1/d})\), so it gives the same tail by the same sandwich with thresholds \(R(1\pm\delta)\).

## 4. Coordinate-boundary tightness, and discrete gap shape

Here a global \(O(R^{-d})\) bound alone would not permit discarding the small-coordinate region. We need a relative-small bound, which follows from the individual dyadic estimates in the uniform upper proof. Sort the tuple as in that proof, take \(U=O_{\mathcal D}(T)\), and restrict the smallest dyadic box to \(A_1\le\eta T\) with fixed \(\eta\in(0,1/2)\). The proportional case there counted \(O(U^{d+1/d}R^{-(d-1)})\) without any restriction, so after normalizing by \(T^{d+1}R^{-d}\) it is \(O(R/T^{1-1/d})=o(1)\). For the plane-spanning case the \(M\le\eta T\) blocks contribute \(O((\eta T)^{d+1}R^{-d})\). For the blocks \(M>\eta T\), if \(s=0,1\), the bin-summed bound is \(O(M R^{-d}\prod_i A_i)\); its dyadic sum gains the factor \(\sum_{A_1\le\eta T}A_1=O(\eta T)\) instead of \(O(M)\). If \(s\ge2\), the bound is \(O(M R^{-d}A_1 A_{s+1}^{s-1}\prod_{i>s}A_i)\). For fixed \(A_{s+1}=B\le C_\mathcal D T\), sum the \(s\) small boxes with the restriction:
\[
 \sum_{\substack{A_1\le\min(B,\eta T),\,A_1\le\cdots\le A_s\le B\\\text{dyadic}}}
 A_1 \ \ll_{s,\mathcal D}\ \eta T(1+\log(1/\eta))^{s-1}.
\]
For \(B\le\eta T\) the unrestricted estimate \(O_s(B)\) is even stronger; otherwise use \(\sum_{j\ge j_0}(j+1)^{s-1}2^{-j}\ll_s 2^{-j_0}(j_0+1)^{s-1}\) with \(A_1=B2^{-j}\). The remaining product in the large boxes has total degree \(d-1\) and contributes \(O(M^{d-1})\). Summing modulus blocks now bounds the *number* of discarded upper-tail tuples by
\[
 O_{d,\mathcal D}\!\left(T^{d+1} R^{-d}
   \left[\eta(1+\log(1/\eta))^{d-2}
                         +R/T^{1-1/d}\right]\right).                             \tag{9}
\]
When \(d=2\) the \(s\ge2\) case is empty. The comparison applies to \(g\) as well since \(g\le f\). For a fixed \(\eta\), \(\mathcal D\cap\{x_i\ge\eta\ {\rm all}\ i\}\) is Jordan measurable and comparable; eventually it has positive volume as \(\eta\downarrow0\). Its contribution to the full-sample leading term carries its volume fraction. Apply (9) and let \(\eta\downarrow0\) after \(T\to\infty\) to prove (1) in full.

For the gap profile first stay in the comparable region. For any fixed \(A>0\), the conditional probability of \(\lambda_2 R\le A\) on \(g/P>R\) tends to zero by (6) and (1). Thus (8) says that the conditional normalized torus distance law tends in \(W_\infty\) in probability to uniform on \([0,1]\). The corresponding continuous gap profile has density equal to the survival function of this distance law; the \(L^1\) error to \(1-t\) is at most this \(W_\infty\) distance, by the one-dimensional CDF formula for \(W_1\). To pass to discrete gap measures, apply the grid-cell/progression calculation from [the random distance-law companion, §3](random-lattice-distance-law-tail.md) at scale \(g\) instead of \(P\). For bounded Lipschitz tests of norm at most one, the errors from the residue Riemann sums and from replacing the Apéry value by the cell distance are \(O((m+\sum_i a_i)/g)\), because all Apéry values are \(\le g+m\). The torus scale \(\rho P=f\) differs from \(g\) by \(m+\sum a_i\), so this also controls the harmless rescaling of support and mass. Uniformly on the comparable region with \(g/P>R\), this bound is \(O(T^{-1/d}/R)\). This establishes the weak shape limit for the discrete finite measures, not total variation convergence of discrete measures to an absolutely continuous law. Finally (9) and (1) permit the same boundary truncation under the conditioning, proving the stated shape on the original region.