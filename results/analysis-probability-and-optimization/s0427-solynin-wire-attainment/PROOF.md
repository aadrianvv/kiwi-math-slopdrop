# Exact one-anchor attainment criterion for Solynin’s wire problem

Let \(D\subset\mathbb C\) be a bounded simply connected domain, \(a,b\in D\), \(a\ne b\), and let \(f:\mathbb D\to D\) be conformal with \(f(0)=a\) and \(f(r)=b\), \(0<r<1\). A wire is a compact continuum \(C\subset\overline D\setminus\{a\}\) containing \(b\) and meeting \(\partial D\). We use the closed-obstacle objective of [Solynin, *How to keep a spot cool?* (2021), printed pp. 739–740 and Problem P2(a) p. 766](https://doi.org/10.5186/aasfm.2021.4648) ([author-uploaded full text](https://www.researchgate.net/publication/353682979_How_to_keep_a_spot_cool)), so hitting a wire on the same turn as leaving \(D\) counts.

Write \(A=\operatorname{Clust}_{t\uparrow1} f(t)\subset\partial D\) for the radial cluster set, \(K_*=\overline{\{f(t):r\le t<1\}}\), and \(s=(1-r)/(1+r)\). Then
\[
 \inf_C\ \omega(a,C,D\setminus C)=v_r:=\frac2\pi\arcsin s,\qquad
 \boxed{\ \text{the infimum is attained iff }\omega_D(a,A)=0.\ }
\]
When attained, \(K_*\) is a minimizer and is contained in every minimizer. More precisely, with \(f^*\) the almost-everywhere radial boundary map, normalized arc-length coordinate \(\theta\in(-\pi,\pi]\), and \(A^*=\{\theta:f^*(e^{i\theta})\in A\}\), the exact penalty of the canonical ray is
\[
 \omega(a,K_*,D\setminus K_*)-v_r
 = \frac{\sqrt{1-s^2}}{2\pi}\int_{A^*}
      \frac{|\tan(\theta/2)|}{\sqrt{\tan^2(\theta/2)+s^2}}\ d\theta .
\tag{1}
\]
The ratio has its continuous limiting interpretation at \(\theta=\pi\). Thus the obstruction is physical harmonic measure of a radial cluster set, not merely the absence of a radial limit. For fixed \(a\), almost every disk direction gives attainment for all anchors on that ray, by Fatou’s theorem. For Jordan plates every direction attains. The companion explicit alternating comb exhibits \(A\) with \(\omega_D(a,A)>0\), disproving unrestricted P2(a) even for one anchor in a bounded simply connected plate.

## Proof

We use the two disk inputs proved in the companion *Solynin’s wire problem: existence, an analytic interior forest, and an unbounded obstruction*: (i) a compact disk continuum which is the closure of its connected interior part has no boundary tie (the crosscut argument in §1); (ii) the Beurling–Nevanlinna lower bound for disk wires through \(r\), with its strict direction equality case (§5). The latter bound \(v_r\) itself is classical; see Solynin (1.4). The exact physical-cluster criterion (and not the disk extremizer) is the new point.

For an admissible physical \(C\), trim to \(\widetilde C\), the closure of the component of \(C\cap D\) containing \(b\). Boundary bumping makes it still admissible. The closure \(\Gamma\) in \(\overline{\mathbb D}\) of \(f^{-1}(\widetilde C\cap D)\) is connected, contains \(r\), avoids zero and touches the circle; its interior part is precisely that preimage. Interior-before-exit probabilities are conformally invariant, for instance by exhaustion by compact interior obstacles and Brownian time change before plate exit. Since there is no tie for the trimmed disk wire,
\[
  \omega(a,C,D\setminus C)
  \ \ge\ \mathbb P_a(\tau_{\widetilde C}<\tau_D)
  \ =\ \omega(0,\Gamma,\mathbb D\setminus\Gamma)\ \ge\ v_r.
\tag{2}
\]
Equality forces \(\Gamma\cap\mathbb D=[r,1)\), hence \(K_*\subset C\). The notation here is \(\tau_E\) for hitting a closed set \(E\) and \(\tau_D\) for exit from the plate.

To approximate the lower bound, choose distinct \(\zeta_j=e^{i\theta_j}\to1\) at which the bounded holomorphic \(f\) has a radial limit, and let \(\delta_j\downarrow0\) with \(1-\delta_j>r\). Use the disk wire consisting of the segment \([r,1-\delta_j]\), the short circular arc at radius \(1-\delta_j\) to \((1-\delta_j)\zeta_j\), and the terminal radial segment to \(\zeta_j\). Its physical image closure is a compact admissible arc with exactly one physical boundary point, the radial limit (which cannot be in \(D\) by continuity of \(f^{-1}\)). There is no boundary tie at this single polar point. The symmetric difference of its disk wire and \([r,1]\) lies in a ball about \(1\) of radius tending to zero. Brownian probability of visiting that ball by disk exit tends to zero by compactness of the stopped path and polarity of \(1\). Thus these physical arcs have objective tending to \(v_r\), giving the claimed infimum. The terminal radius, rather than an unspecified curve approaching \(\zeta_j\), is what makes Fatou’s theorem sufficient.

It remains to evaluate the closed-hit probability of \(K_*\). Its interior part is exactly the image of \([r,1)\), and its plate-boundary part is exactly \(A\), so the excess over the interior probability \(v_r\) is the probability that disk Brownian motion avoids that slit until it exits the circle, and that its limiting physical boundary value lies in \(A\). To identify this boundary value, both coordinates of the bounded \(f\) are Poisson extensions of their radial traces. Along the disk Brownian path stopped at its circle exit, the bounded harmonic martingales are the conditional expectations of those traces at the terminal circle point. They converge to the traces at that point because the terminal position is measurable from the path strictly before exit. Under conformal Brownian time change, the physical path therefore has terminal position \(f^*\) evaluated at the disk exit, almost surely. Restricting to paths that do not hit the interior slit does not change this almost-sure identification. Also \(\omega_D(a,A)=\operatorname{Leb}(A^*)/(2\pi)\) by the same argument without the slit.

The slit disk maps to a right half-plane by
\[
 w=\frac{1-z}{1+z},\qquad \xi=\sqrt{w^2-s^2},
\]
with the right-half-plane branch. In the first coordinate the slit is \([0,s]\); squaring removes the half-line \((-\infty,s^2]\), after which the shifted square root gives the claimed half-plane. The start maps to \(\sqrt{1-s^2}\). At \(z=e^{i\theta}\ne1,-1\), \(w=-i\tan(\theta/2)\), and the boundary \(\xi\)-coordinate is imaginary of modulus \(\sqrt{\tan^2(\theta/2)+s^2}\). Substituting in the half-plane Poisson kernel, with \(|d\tan(\theta/2)/d\theta|=(1+\tan^2(\theta/2))/2\), gives the density in (1); the slit sides supply the omitted imaginary segment. In particular the circle part of slit harmonic measure is equivalent to arc length off the tip at \(1\). Formula (1) vanishes exactly when \(\omega_D(a,A)=0\), proving sufficiency by using \(K_*\), and necessity by (2) and monotonicity.
