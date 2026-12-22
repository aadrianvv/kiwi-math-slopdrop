# Bishop's fixed-inradius harmonic-measure exponent is attained

*Research draft, 17 December 2026. This proves existence of an extremal domain, not a value or a proposed geometry for the extremizer.*

Let \(\mathcal B\) consist of simply connected planar domains \(D\ni0\) of inradius at most one. Write \(\omega_D(R)=\omega(0,\partial D\cap\{|z|\ge R\},D)\) and
\[
  \beta(D)=\sup\{b>0:\exists C_D<\infty\ \forall R>0,\ 
                           \omega_D(R)\le C_D e^{-bR}\},\qquad
  \beta_0=\inf_{D\in\mathcal B}\beta(D).
\]
The same \(\beta_0\) is obtained when the inradius is required to equal one, by dilating any smaller-inradius domain. These are precisely the 2001 and 1998 normalizations of Betsakos, respectively.

**Theorem.** There is \(D_*\in\mathcal B\) of inradius one such that \(\beta(D_*)=\beta_0\). In fact, for the Brownian exit time \(\tau_{D_*}\) and every \(R>0\),
\[
 \Pr_0\left(\max_{0\le s\le\tau_{D_*}}|B_s|\ge R\right)\ge e^{-\beta_0 R}.
 \tag{1}
\]
In particular \(\omega_{D_*}(R)\ge \tfrac12 e^{-\beta_0(R+L)}\) for one absolute \(L>0\).

## 1. Closed escape events and the original exponent

Use free planar Brownian motion on one whole-plane path space, stopping it at \(\tau_D=\inf\{s:B_s\notin D\}\). Let \(\sigma_R=\inf\{s:|B_s|=R\}\) and put
\[
  p_D(R)=\Pr_0(\sigma_R\le\tau_D).
\]
The non-strict inequality retains paths exiting exactly on the target circle. We will use the planar Beurling estimate in the form
\[
 \Pr_z\!\left(\inf\{s:|B_s-z|=r\}\le\tau_D\right)
       \le C_{\rm B}\sqrt{\operatorname{dist}(z,D^c)/r}
 \qquad (D\text{ simply connected and proper},\ z\in D).
 \tag{2}
\]
For clarity, this follows by translating the pole to \(0\), applying the usual Beurling projection comparison inside radius \(r/2\), and bounding the slit-disk escape probability by a constant times the square root of the nearest complementary radius divided by \(r/2\). The complement of a proper simply connected planar domain is connected on the Riemann sphere and contains infinity, so its radial projection includes every radius beyond the distance to it. The comparison at \(r/2\) handles any simultaneous exit at \(r\); if the nearest distance is at least \(r/2\) the estimate is trivial on increasing \(C_{\rm B}\). See [Lawler, *Schramm–Loewner evolution*, §2.4, the Beurling projection theorem and estimate](https://math.uchicago.edu/~lawler/pims2010.pdf#page=17). By (2) with \(r\to\infty\), and almost-sure unboundedness of free Brownian motion, \(\tau_D\) is finite almost surely. Thus \(p_D(R)\) is the probability of a closed upper tail of the stopped-path maximum.

For \(D\in\mathcal B\), every interior point has distance at most one from \(D^c\). Fix \(L\) large enough that \(C_{\rm B}/\sqrt L\le1/2\). Starting at an interior point \(z\) of modulus \(R+L\), (2) gives probability at least \(1/2\) of exiting \(D\) before traveling distance \(L\) from \(z\); the exit then has modulus at least \(R\). At a simultaneous exit at \(R+L\) this is automatic. Thus, by strong Markov at \(\sigma_{R+L}\) and the probabilistic interpretation of harmonic measure,
\[
                      \tfrac12 p_D(R+L)\le\omega_D(R)\le p_D(R).
 \tag{3}
\]
Consequently the original \(\beta(D)\) equals the exponent defined using \(p_D\), including in domains with irregular boundary. This shift comparison is not an assertion that the unshifted tails are comparable for all simply connected domains. The known bounds of Betsakos give \(0<\beta_0<\infty\); only these qualitative facts are required.

## 2. A finite family of escape tests must be simultaneously feasible

Let \(b>\beta_0\) and fix a nonempty finite set \(F\subset(0,\infty)\). We claim there is \(D\in\mathcal B\) with \(p_D(r)\ge e^{-br}\) for every \(r\in F\). If not, for each fixed \(D\in\mathcal B\) and \(z\in D\) choose the first failing radius \(r(z)\in F\) in a fixed ordering, for the translated domain \(D-z\). This is a Borel function of \(z\). Indeed for each fixed radius, the probability is that the translated increment path remains in \(D\) up to but not necessarily at its first hit of that radius. This is a jointly measurable event: on each compact truncated time interval ending \(1/m\) before the increment hitting time, require the minimum distance to the closed complement to be positive, and intersect the resulting events over \(m\). The minimum of this continuous distance can be evaluated along a countable dense time set, also including the truncated endpoint.

Run Brownian motion, and at each successful stopping point \(z\) stop next when it moves distance \(r(z)\) from that point, or exits \(D\). Call a round successful only if the radius is hit strictly before exit. Conditional on the past, the chance of success is at most \(p_{D-z}(r(z))\le e^{-br(z)}\). Let \(S_j\) be the sum of the radii after \(j\) successful rounds. Set the random variable \(X_j=e^{b S_j}\) on paths surviving \(j\) rounds and \(X_j=0\) after a failure. These variables are a nonnegative supermartingale in the successive stopped filtration, with \(X_0=1\), by the preceding bound and the strong Markov property. The standard maximal inequality gives probability at most \(e^{-bA}\) of ever having \(S_j\ge A\) in successful rounds.

Write \(r_{\max}=\max F\). On \(\{\sigma_R\le\tau_D\}\) there have been successful rounds of total radius at least \(R-r_{\max}\) by the time the path hits \(R\), since each step moves by at most its radius and the final partial or failed round contributes at most \(r_{\max}\). There cannot be infinitely many completed rounds in finite time, since their radii are bounded below by \(\min F>0\) and the path is continuous. This argument includes the case that the hit of \(R\) is itself the exit. Therefore for \(R>r_{\max}\),
\[
                         p_D(R)\le e^{-b(R-r_{\max})}.
\]
This applies to every \(D\) under the assumed failure of simultaneous feasibility, forcing \(\beta(D)\ge b\) by (3), a contradiction. The claim follows.

## 3. Upper semicontinuity in the Carathéodory kernel limit

Suppose proper simply connected domains \(D_n\ni0\) converge to a proper simply connected domain \(D\ni0\) in the pointed Carathéodory sense, meaning that every subsequence has the same kernel \(D\). For every \(R>0\),
\[
            \delta_n(R):=\sup_{z\in\partial D\cap\overline B(0,R)}
                              \operatorname{dist}(z,D_n^c)\longrightarrow0
 \tag{4}
\]
(with empty supremum zero). Otherwise there is a subsequence of boundary points \(z_n\to z\in\partial D\cap\overline B(0,R)\) with distance at least some \(\epsilon>0\) from \(D_n^c\). Then \(B(z,\epsilon/2)\subset D_n\) for that subsequence eventually. Its union with \(D\) is connected and open, contains \(0\), and all its compact subsets are eventually in those domains: cover them by finitely many small closed balls lying in one or the other of the two open sets. Since the union strictly contains \(D\), this contradicts the subsequence kernel assumption. This proves (4) and does not assume any pointwise inclusion of \(D_n\) in \(D\).

Couple all domains using the same Brownian path from \(0\). Fix \(0<\eta<R\). On \(\{\sigma_R\le\tau_{D_n}\}\) outside \(\{\sigma_{R-\eta}\le\tau_D\}\), at the stopping time \(\tau_D\) the path is inside \(D_n\), at a point of \(\partial D\) of modulus less than \(R-\eta\). It must then move distance at least \(\eta\) before or at its exit from \(D_n\). By (4), (2), and strong Markov at \(\tau_D\), the probability of this event is at most \(C_{\rm B}\sqrt{\delta_n(R)/\eta}\). More explicitly, the restrictions \(\tau_D<\sigma_{R-\eta}\) and \(\tau_D<\tau_{D_n}\) are known at \(\tau_D\); the subsequent excursion is estimated conditionally from \(B_{\tau_D}\). Consequently
\[
        p_{D_n}(R)\le p_D(R-\eta)+C_{\rm B}\sqrt{\delta_n(R)/\eta}.
\]
First take \(\limsup_n\), then let \(\eta\downarrow0\). The events defining \(p_D(R-\eta)\) decrease to the closed upper-tail event for \(R\), since \(\tau_D\) is finite and the path continuous. This proves the required upper semicontinuity
\[
                            p_D(R)\ge\limsup_n p_{D_n}(R).
 \tag{5}
\]

## 4. Attainment

For each \(n\), apply §2 with \(b=\beta_0+1/n\) and \(F_n=\{j/n:1\le j\le n^2\}\) to find a domain \(D_n\). These domains satisfy \(p_{D_n}(1)\ge e^{-(\beta_0+1)}\). By (2), their root distances \(\operatorname{dist}(0,D_n^c)\) are bounded uniformly below, and by the inradius assumption they are at most one. Normalize the Riemann maps \(f_n:\mathbb D\to D_n\) by \(f_n(0)=0,\ f_n'(0)>0\). The Schwarz lemma applied to the inverse on the root disk and the Koebe quarter theorem put \(f_n'(0)\) in a fixed positive compact interval. Normal-family compactness of normalized univalent maps gives a locally uniform subsequential limit \(f\), univalent and nonconstant. By the Carathéodory kernel theorem, that subsequence has pointed kernel limit \(D_*=f(\mathbb D)\). Its inradius is at most one: any closed disk of radius greater than one contained in \(D_*\) would eventually be contained in \(D_n\). In particular \(D_*\) is proper and belongs to \(\mathcal B\).

For fixed \(R>0\) take \(r_n=\lceil nR\rceil/n\), in \(F_n\) for large \(n\). Monotonicity and the choice of \(D_n\) give \(p_{D_n}(R)\ge p_{D_n}(r_n)\ge e^{-(\beta_0+1/n)r_n}\). Then (5) yields (1). Now (3) proves \(\omega_{D_*}(R)\ge\tfrac12 e^{-\beta_0(R+L)}\), forcing \(\beta(D_*)\le\beta_0\). The reverse inequality is by definition. Finally, if the inradius of \(D_*\) were \(r_0<1\), dilation by \(1/r_0\) would give an admissible domain of exponent \(r_0\beta_0<\beta_0\) by Brownian scaling. Hence the inradius is exactly one.

## Prior and scope

[Betsakos, *Harmonic measure on simply connected domains of fixed inradius*, Ark. Mat. 36 (1998), 275–306](https://projecteuclid.org/journals/arkiv-for-matematik/volume-36/issue-2/Harmonic-measure-on-simply-connected-domains-of-fixed-inradius/10.1007/BF02384770.full), defines the exponent on p.276, disproves Bishop's original strip prediction, gives bounds on \(\beta_0\), and determines the extremizer in a restrictive symmetric vertically convex class. [Betsakos, *Geometric Theorems and Problems for Harmonic Measure*, Rocky Mountain J. Math. 31 (2001), Problem 4 and p.789](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-31/issue-3/Geometric-Theorems-and-Problems-for-Harmonic-Measure/10.1216/rmjm/1020171668.pdf#page=17) explicitly notes that even existence of an extremal domain for the full class was unknown. The theorem above answers that existence question, not the exact exponent or whether a particular comb is extremal. The disk-radius shift in (3) also does not contradict [Karafyllia's negative result on the unshifted harmonic-measure comparison](https://arxiv.org/abs/1909.00026). Targeted searches for attainment in the fixed-inradius problem did not locate a competing result.
