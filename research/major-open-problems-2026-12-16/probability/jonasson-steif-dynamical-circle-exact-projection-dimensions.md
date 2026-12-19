# Exact space and time projection dimensions for dynamical Dvoretzky covering

Research proof, 19 December 2026.

[Jonasson–Steif, *Annals of Probability* 36 (2008), 739–764, Further Question 2](https://arxiv.org/pdf/math/0606297#page=25), posed already in [June 2006 arXiv v1 §5](https://arxiv.org/pdf/math/0606297v1#page=28), ask to turn the inequalities in their Brownian Theorem 1.4(iii) into equalities. We do so on their entire \(\ell_i=\Theta(1/i)\) range, and also obtain equality in the corresponding Poisson Theorem 1.5(iii) inequalities for every \(\alpha>0\). The source's upper bounds and its joint space–time dimension are prior. The new lower bounds use projected, rather than joint Euclidean, energies of the standard vacant-set measures. This is separate from the [uniform-in-time spatial slice dimensions](jonasson-steif-dynamical-circle-vacant-every-time-dimension.md) answering their Question 3. A targeted search did not locate the exact projection assertions in the primary literature; the separate homogeneous-resetting threshold problem is not an input or a claim.

Let \(U_i(t)\) be independent stationary standard Brownian motions on the circle, or independent stationary resetting centers at rates \(\ell_i^{-\alpha}\). In the former case write \(\rho=2\), in the latter \(\rho=\alpha>0\). As in the source, let \(F_t\) be the set covered by at most finitely many length-\(\ell_i\) arcs at time \(t\in[0,1]\). Put
\[
 S_n=\sum_{i\le n}\ell_i,\qquad
 \beta_0=\inf\left\{\beta:\sum_{n\ge1}\frac{e^{S_n}}{n^{1+\beta}}<\infty\right\},
 \qquad
 A=\{(t,x):x\in F_t\}.
\]
Here \(A\) is the space–time set, not any one slice, and \(\pi_x,\pi_t\) denote its two coordinate projections.

**Theorem.** Under the source's hypothesis \(\ell_i=\Theta(1/i)\), almost surely
\[
 \dim_{\rm H}\pi_x A=\min\{1,(1+\rho-\beta_0)_+\},\qquad
 \dim_{\rm H}\pi_t A=\min\{1,(1+\rho-\beta_0)_+/\rho\}.                   \tag{1}
\]
As in the source, a zero-dimensional projection statement makes no nonemptiness assertion. In particular for \(\ell_i=c/i\) one substitutes \(\beta_0=c\).

## 1. The two-point bound, with exact coefficient on the harmonic sum

All kernels below can be taken after throwing away an arbitrary fixed finite prefix; do this initially so \(\ell_i\le1/4\). Let \(u_n=\prod_{i\le n}(1-\ell_i)\) and let \(A_n\) be the set where none of the first \(n\) retained arcs covers \((t,x)\). For two points with time difference \(v\in[0,1]\) and shorter-arc spatial separation \(y\in[0,1/2]\), set \(r=y\vee v^{1/\rho}\) and \(W(r)=\exp(S_{\lceil1/r\rceil})\) for \(r>0\). We have
\[
 \frac{\mathbb P((t,x),(t',x')\in A_n)}{u_n^2}
                   \le C W(r),                                       \tag{2}
\]
uniformly in \(n\). This is the upper side of the source's two-point calculation; we record details because the coefficient of \(S_n\), not just an unspecified multiple, matters.

Write \(q_i\) for the probability that the \(i\)-th arc covers both points. Independence across indices gives factors \((1-2\ell_i+q_i)/(1-\ell_i)^2\); their logarithms are at most \(q_i+C\ell_i^2\). The squared lengths are summable. The indices with \(\ell_i\ge r/2\) give \(\sum q_i\le\sum_{\ell_i\ge r/2}\ell_i\le S_{\lceil C'/r\rceil}\le S_{\lceil1/r\rceil}+C''\), by the upper harmonic bound.

For the other indices in the Brownian case \(q_i=\mathbb E[(\ell_i-d(U_v,y))_+]\), where \(U_v\) is a Brownian increment started at zero on the circle. When \(\sqrt v\ge y\), the wrapped Gaussian density is bounded by \(C/\sqrt v\), and \(\sum_{\ell_i<r/2}\ell_i^2\le C r\) by the lower harmonic bound on \(\ell_i\). When \(y>\sqrt v>0\), any potential overlap for \(\ell_i<y/2\) lies at distance at least \(y/2\) from the starting point; the wrapped Gaussian bound there is \(C v^{-1/2}\exp(-c y^2/v)\). Thus the sum of small-radius contributions is bounded in this case too, since \((y/\sqrt v)e^{-c y^2/v}\) is bounded. At \(v=0\) the small-radius terms vanish. For the Poisson model, exactly
\[
 q_i=e^{-v/\ell_i^\rho}(\ell_i-y)_++(1-e^{-v/\ell_i^\rho})\ell_i^2.
\]
If \(r=y\) there is no contribution from the first term for \(\ell_i<r/2\); if \(r=v^{1/\rho}\), those contributions sum to \(O(1)\) since \(i\ge c/r\) and \(\ell_i e^{-v/\ell_i^\rho}\le C i^{-1}e^{-c'(ir)^\rho}\). These observations prove (2). For any \(\beta>\beta_0\),
\[
                         \int_0^1 r^{\beta-1}W(r)\,dr<\infty,           \tag{3}
\]
by partitioning according to \(\lceil1/r\rceil\) and using the defining convergent series.

## 2. Projected Frostman energies

On the compact space \([0,1]\times\mathbb T\) take the usual random measure
\(d\mu_n=u_n^{-1}1_{A_n}(t,x)\,dt\,dm(x)\), where \(m\) is Haar probability. Its expected mass is one. For a measure on the circle or line let \(I_s(\zeta)=\iint d(a,b)^{-s}\zeta(da)\zeta(db)\). Stationarity and (2) give, for \(0<s<1\), a uniform bound on the expected projected spatial energy by a constant times
\[
  \int_0^1\int_0^1 y^{-s}W(y\vee v^{1/\rho})\,dv\,dy
     =\left(1+\frac{\rho}{1-s}\right)\int_0^1 r^{\rho-s}W(r)\,dr.        \tag{4}
\]
To see this, integrate first in \(v\le y^\rho\), then use \(v=r^\rho\) in the other region and integrate \(y\le r\). Similarly the time-projected energy is controlled by
\[
  \int_0^1\int_0^1 v^{-s}W(y\vee v^{1/\rho})\,dv\,dy
     =\left(\frac1{1-s}+\rho\right)\int_0^1 r^{\rho(1-s)}W(r)\,dr.        \tag{5}
\]
In each display the integral on the left uses a unit square dominating the time-difference and circle-separation integration. Thus the spatial \(s\)-energy is uniformly bounded in expectation for \(s<\min(1,1+\rho-\beta_0)\), and the time \(s\)-energy for \(s<\min(1,(1+\rho-\beta_0)/\rho)\). The second moment of total mass is also bounded whenever either positive range is nonempty, by the same calculation at \(s=0\).

Here are the support and probability details. In either positive range choose a further tiny time exponent \(\tau>0\) with \(1+\rho-\rho\tau>\beta_0\); impose its energy bound in addition to the desired projected energy. Paley–Zygmund for \(\mu_n([0,1]\times\mathbb T)\), then Markov's inequality for the energies and total mass, give an \(n\)-uniform positive probability on which the mass is between \(1/2\) and a fixed finite constant and both energies are bounded by a fixed constant. With positive probability this occurs along infinitely many \(n\) (no independence needed). On that event take a weak limit along a further subsequence. It has positive mass and the two energies are finite by lower semicontinuity, since projections are continuous and the energy kernels are nonnegative lower semicontinuous.

For Brownian centers, \(\mu\) is supported on the closed set where no retained arc covers the point. In the Poisson case define the compact set
\[
 K_N=\bigcap_{i\ge N}\overline{\{(t,x):x\text{ is outside the }i\text{-th arc at }t\}} .
\]
Then \(\mu\) is supported on \(K_N\) for the chosen suffix \(N\), because \(\mu_n\) is carried by every particular closure once \(n\) reaches that index. Any point of \(K_N\) outside the countable set of time coordinates that are jumps of one of the Poisson motions is genuinely vacant for every arc of the suffix: a fixed covering arc at such a time would cover an open neighborhood of the point in space–time. The extra finite positive time energy makes the time projection atomless, so all these exceptional time coordinates carry zero \(\mu\)-mass. Consequently \(\mu\) gives full mass to the actual vacant set in the needed sense, and the desired projected finite energy yields the corresponding lower Hausdorff bound.

To upgrade the probability to one without any projection measurability shortcut, consider the event that there exists a positive-mass measure on some \(K_N\) with the two finite energies (use the same compact closures for Brownian). This event is measurable: one can normalize mass, bound both energies by an integer, and impose the compact support constraints for finite intersections first, then use weak compactness and energy lower semicontinuity. The finite-prefix random compact support sets are measurable (continuous centers in the Brownian case and finitely many time slabs per arc in the Poisson case). The event depends only on the tail of the independent center trajectories, since the \(K_N\) increase and the existential quantifier can start at any \(N\). Kolmogorov's zero–one law makes it probability one. The preceding removal of jump times applies to any witnessing measure, so the resulting lower bound concerns \(A\), not the enlarged compact closures. Taking a countable set of \(s\) approaching each positive target value and combining with the source's Theorems 1.4(iii)(b),(c) and 1.5(iii)(b),(c) proves (1).