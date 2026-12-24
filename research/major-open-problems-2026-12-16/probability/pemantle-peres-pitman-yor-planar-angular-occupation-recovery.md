# The planar Brownian path's occupation measure is recoverable from angles alone

**Theorem.** Let \(W\) be standard planar Brownian motion from zero, observed for unit time. Let
\[
 \mathcal O(E)=\int_0^1{\bf1}_{\{W_t\in E\}}\,dt,\qquad
 \mu_0(A)=\int_0^1{\bf1}_{\{\arg W_t\in A\}}\,dt
\]
be its planar and angular occupation measures. There is a Borel map of angular probability measures to planar probability measures whose value at \(\mu_0\) is almost surely \(\mathcal O\). In particular its compact trace is recoverable, and so is its terminal point \(W_1\) (hence its terminal angle).

**Exact target and prior.** This gives the opposite answer to [Pemantle–Peres–Pitman–Yor, *Where Did the Brownian Particle Go?*, EJP 6 (2001), paper 10, Conjecture 1.3, p. 5](https://arxiv.org/pdf/math/0404097#page=5), which says no such measurable recovery map exists for the planar trace from angular occupation. Their abstract also specifically conjectures non-recovery of the terminal angle. Their theorem treats trace and endpoint from **angular** occupation in \(d\ge3\), and the remark before Conjecture 1.3 says the endpoint in \(d=2\) follows from the **full planar** occupation measure by their cut-point argument (see §5, paragraph above Lemma 5.1 for the planar applicability). We use that last implication only, not a prior angular reconstruction in dimension two. Recovery from the complete angular measure does not contradict their identity when conditioning on a single number \(\mu_0(A)\). The existence of continuous unweighted angular local time was credited in their paper to Bass–Khoshnevisan. The classical spatial quadratic variation of ordinary Brownian local time belongs to the context of [Perkins, *Local time is a semi-martingale* (1982)](https://doi.org/10.1007/BF01957098). The proof below derives a weighted mixed spatial covariation directly, then iterates it to recover all radial moments; it does not assume that the weighted fields are semimartingales in angle or use a Ray–Knight description. Targeted searches for the authors' conjecture and angular local-time recovery did not find an exact predecessor. Research manuscript. Independently checked internally; not externally refereed. The time-ordered path is not claimed recoverable.

## 1. Angular data and a Green-kernel formula

Use angles in \(\mathbb T=\mathbb R/(L\mathbb Z)\) with \(L=2\pi\); write \(\theta_t=\arg W_t\), \(R_t=|W_t|\). For nonnegative even \(p\), define the weighted angular measure
\[
 \mu_p(A)=\int_0^1 R_t^p{\bf1}_{\{\theta_t\in A\}}\,dt .
\tag{1}
\]
Take \(R^0=1\). The values assigned to angles at zero are immaterial. Planar Brownian motion a.s. avoids zero at all \(t>0\): after each deterministic positive time this is the annulus hitting calculation with the harmonic function \(\log |x|\), sending the inner radius to zero and then the outer radius to infinity. Let \(U,V\) be the Brownian stochastic integrals of the radial and positively oriented tangential unit vectors against \(W\), respectively. They have unit quadratic variations and zero cross variation. No independence of angular and radial occupation data is needed. The supremum of \(R\) on \([0,1]\) has all finite moments (by the usual one-dimensional reflection bound in each coordinate).

Let \(g\) be the continuous periodic function given by \(g(x)=x-x^2/L\) on \([0,L]\); its distributional second derivative is \(2\delta_0-2/L\). Denote its mollification by \(g_\epsilon=g*\rho_\epsilon\), where \(\rho_\epsilon\) is a periodic nonnegative smooth even approximate identity of integral one and support in angular distance \(\epsilon\). Derivatives and kernels use arclength, not normalized Haar measure. For fixed \(a\in\mathbb T\) apply Itô's formula to \(R_t^{p+2}g_\epsilon(\theta_t-a)\). Away from zero this is the ordinary smooth planar function in polar coordinates. Apply first after a positive deterministic time and send it to zero: the product's initial term tends to zero, its stochastic integrands are bounded by constants times \(R^{p+1}\), and its drift integrands by constants (for fixed \(\epsilon\)) times \(R^p\). Thus the limiting formula holds in \(L^2\), or for each term separately by Itô isometry and dominated convergence. The polar Laplacian of the product is \(R^p[(p+2)^2g_\epsilon+g_\epsilon'']\); the angular part of its stochastic differential is \(R^{p+1}g_\epsilon' dV\). Rearrangement gives
\[
\begin{split}
(\rho_\epsilon*\mu_p)(a)
={}&R_1^{p+2}g_\epsilon(\theta_1-a)+\frac{\mu_p(\mathbb T)}{L}\\
&-(p+2)\int_0^1 R_t^{p+1}g_\epsilon(\theta_t-a)\,dU_t
 -\frac{(p+2)^2}{2}\int_0^1 R_t^p g_\epsilon(\theta_t-a)\,dt\\
&-\int_0^1 R_t^{p+1}g_\epsilon'(\theta_t-a)\,dV_t.
\end{split}
\tag{2}
\]
For each deterministic \(a\), let \(F_p(a)\) be the right side with \(g,g'\) in place of their mollifications; define \(g'(0)\) arbitrarily. This is a well-defined random variable. Uniform Lipschitzness of \(g\) bounds its uniform mollification error by \(C\epsilon\). The derivative error is bounded, is \(O(\epsilon)\) outside the \(\epsilon\)-neighborhood of the jump, and each deterministic angle has zero time occupation almost surely. More quantitatively, at every positive deterministic time the angle is uniform and independent of \(R_t\) by rotation invariance. Itô isometry and the radial moment bounds give
\[
 {\mathbb E}\big|(\rho_\epsilon*\mu_p)(a)-F_p(a)\big|^2\le C_p\epsilon
\tag{3}
\]
(with a constant independent of \(a\)). Hence at every point in the countable dyadic angular grid, simultaneously for all nonnegative even \(p\), \(F_p(a)\) is the almost sure limit of the convolutions for \(\epsilon=2^{-n}\), by Chebyshev and Borel–Cantelli. It is therefore accessible from \(\mu_p\) by a Borel evaluation rule, assigning zero when the limit does not exist. There is no need to assume a continuous density version or to evaluate it at random mesh points.

## 2. Mixed angular spatial quadratic variation

Let \(A\) be a dyadic angular arc, including the full circle if desired. At mesh level \(n\) large enough, partition \(A\) into successive arcs \(I_i=[a_i,a_{i+1})\) of mesh \(L2^{-n}\) in a consistent unwrapped angular coordinate. Write \(\Delta_i=a_{i+1}-a_i\) and
\[
 M_i^p(s)=\int_0^s R_t^{p+1}{\bf1}_{\{\theta_t\in I_i\}}\,dV_t .
\]
Transporting the derivative's jump around the circle gives, away from arc endpoints,
\[
 g'(\theta-a_{i+1})-g'(\theta-a_i)
      =2\Delta_i/L-2{\bf1}_{\{\theta\in I_i\}} .
\]
The endpoints have zero time occupation. Subtracting the formulas for \(F_p\) at the two ends in (2) therefore gives
\[
 F_p(a_{i+1})-F_p(a_i)=2M_i^p(1)+E_i^p,\qquad
 {\mathbb E}|E_i^p|^2\le C_p\Delta_i^2 .
\tag{4}
\]
Indeed all remaining kernel differences in (2) are Lipschitz in the angle, and the extra \(g'\) term is just its constant \(2\Delta_i/L\) times a single square-integrable martingale value. For both stochastic terms use Itô isometry. In particular \(\sum_i{\mathbb E}|E_i^p|^2\to0\), whereas \(\sum_i{\mathbb E}|M_i^p(1)|^2\) is bounded by \({\mathbb E}\int_0^1 R_t^{2p+2}dt\). By Cauchy–Schwarz, in the mixed sums of products of increments the errors in (4) can all be omitted in \(L^1\).

The main sums of products converge to their chronological brackets:
\[
 \sum_i M_i^p(1)M_i^q(1)
      \longrightarrow\mu_{p+q+2}(A)\quad\hbox{in }L^2 .
\tag{5}
\]
Here is the justification despite the random integrands. For each fixed \(p\) the brackets
\[
 H_i^p=\langle M_i^p\rangle_1
     =\int_0^1 R_t^{2p+2}{\bf1}_{\{\theta_t\in I_i\}}\,dt
\]
satisfy \(\sum_i{\mathbb E}(H_i^p)^2\to0\). Write the sum as a double time integral; its indicator can be nonzero only when the two angles are in the same cell. For any distinct positive deterministic times the probability of angle equality is zero, by conditioning on the earlier planar value and using the later nondegenerate Gaussian transition. Therefore the indicator tends to zero almost everywhere by Fubini; dominance follows from the finite moment of \(\sup R^{4p+4}\). By Burkholder–Davis–Gundy,
\[
 {\mathbb E}\max_i\sup_{s\le1}|M_i^p(s)|^4
 \le C\sum_i{\mathbb E}(H_i^p)^2\longrightarrow0 .
\]
Itô's product formula expresses the left minus the right of (5) as one terminal stochastic integral against \(V\), with integrand
\[
 \sum_i{\bf1}_{\{\theta_t\in I_i\}}
 \bigl(M_i^p(t)R_t^{q+1}+M_i^q(t)R_t^{p+1}\bigr).
\]
Indeed \(\sum_i\langle M_i^p,M_i^q\rangle_1=\mu_{p+q+2}(A)\). At a given time at most one summand is nonzero, so Itô isometry bounds the squared norm by twice the sum of terms of the form
\[
 {\mathbb E}\left[\max_i\sup_{s\le1}|M_i^p(s)|^2
                         \int_0^1 R_t^{2q+2}\,dt\right]\longrightarrow0
\]
by the fourth-moment estimate and Cauchy–Schwarz. This proves (5).

Combining (4)–(5) yields the extraction identity
\[
 \boxed{\displaystyle
 \sum_{I_i\subset A}
 [F_p(a_{i+1})-F_p(a_i)]
 [F_q(a_{i+1})-F_q(a_i)]
 \longrightarrow 4\,\mu_{p+q+2}(A)
 \quad\hbox{in probability}.}
\tag{6}
\]
In particular the mixed covariation is needed: iterating squares alone would only recover a lacunary list of powers.

## 3. Reconstruction and measurability

Start with \(\mu_0\). Equation (3) recovers its dyadic values \(F_0(a)\). Equation (6) with \(p=q=0\) recovers \(\mu_2\) at all dyadic arcs: the limit in probability has a deterministic subsequence converging almost surely, simultaneously for the countably many arcs by diagonal extraction. Use \((p,q)=(0,2n)\) successively to recover \(\mu_{2n+2}\) from \(\mu_0,\mu_{2n}\). For complete precision, select the deterministic subsequences using the Brownian law for every countable choice of powers and arcs; their resulting a.s. limits are measurable functions of the appropriate data. Dyadic half-open arcs and the total mass determine each finite Borel measure on the circle. Their evaluation map is Borel and injective on the standard Borel space of finite nonnegative circle measures, so its inverse on its image is Borel (and can be assigned a default elsewhere). This gives joint Borel recovery of all the even-weight measures.

Now let \(\Lambda\) be Brownian occupation in coordinates \((u,\theta)=(R^2,\arg W)\). Its support is contained in \([0,K]\times\mathbb T\) for some finite sample-dependent \(K\). For each dyadic arc \(A\) and every integer \(n\ge0\) the known number
\[
 \int u^n{\bf1}_{\{\theta\in A\}}\,d\Lambda(u,\theta)=\mu_{2n}(A)
\]
is its radial moment on that arc. These determine \(\Lambda\): any two compactly supported candidates can be put in one common compact radial interval, and polynomials approximate every continuous function of \(u\) there. Thus the radial measures on the dyadic arc restrictions agree, and hence the joint measures agree on a generating family of rectangles. The same countable-evaluation argument gives a Borel inverse on compactly supported candidates (a standard Borel subspace, as the union over integer radial bounds of the corresponding closed support subspaces). Pushing \(\Lambda\) forward by \((u,\theta)\mapsto\sqrt u(\cos\theta,\sin\theta)\) is the requested reconstruction of \(\mathcal O\).

The support of \(\mathcal O\) is exactly the path trace: every neighborhood of a path point is visited on a time interval of positive length by continuity, including at either endpoint, and points outside the compact trace have neighborhoods with zero occupation. Taking the support is measurable, since hitting an open set is equivalent to positive measure of that set. Finally apply the planar endpoint recovery from full planar occupation proved in the original source's indicated cut-point argument. This concludes the two negative answers to the source's non-recovery conjectures.
