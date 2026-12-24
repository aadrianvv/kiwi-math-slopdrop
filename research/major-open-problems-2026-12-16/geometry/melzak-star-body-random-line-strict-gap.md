# Why the sharp higher-dimensional section bound is not sharp for lines

This companion to [Melzak’s random-section problem](melzak-star-body-random-section-connectivity.md) establishes a qualitative dimensional threshold at two. It does not identify the exact infimum for lines. Targeted searches located the original 1968 Problem 6 and classical Crofton theory but no earlier strict gap of this form.

**Theorem.** Fix \(d\ge2\) and \(0<s<t\). Among compact \(K\subset tB^d\) with \(sB^d\subset\ker K\), the infimum of the probability that a motion-invariant random line gives a connected section, conditional on hitting \(K\), is **strictly bigger** than \((s/t)^{d-1}\). This also holds for simply connected line sections, since every nonempty connected subset of a line is contractible. No sharp-radius hypothesis is needed. By contrast the companion proves that for every dimension \(2\le k<d\) the elementary lower bound \((s/t)^{d-k}\) is sharp, even with the radii sharp.

## 1. A regularity and compactness observation

Scale to \(t=1\). Use oriented lines \(y+\mathbb R e\), where \(e\in S^{d-1}\) has probability spherical measure and \(y\in e^\perp\) has Lebesgue measure, with the resulting measure denoted \(\mu\). This gives the same probabilities as unoriented lines. Every line with \(|y|\le s\) has a connected section, and every hit has \(|y|\le1\).

Every admissible \(K\) is the radial body of \(\rho:S^{d-1}\to[s,1]\), and \(\rho\) is uniformly Lipschitz. To see this, for \(q=\rho(\omega)\omega\in K\), the cone \(\operatorname{conv}(sB^d,q)\subset K\) contains \((1-b)q+b sB^d\). If \(|\theta-\omega|=\delta\), choose \(b=\rho(\omega)\delta/(s+\rho(\omega)\delta)\); then \((1-b)\rho(\omega)\theta\in K\). This bounds \(\rho(\omega)-\rho(\theta)\) by \(\delta/s\), and the reverse bound follows by symmetry. Thus the radial surface map is Lipschitz, with uniformly bounded surface area. Equivalently, for comparison to the unit ball, if \(\operatorname{dist}_{\mathrm H}(K,B^d)\le\delta\), then for every \(\omega\) there is a \(q\in K\) with \(|q-\omega|\le\delta\), and the same inclusion \((1-b)q+b sB^d\subset K\) with \(b=\delta/(s+\delta)\) gives \((1-b)\omega\in K\). Hence \(K\) contains \((1-b)B^d\).

Suppose the elementary bound could be approached by \(K_j\). The connected-hit measure is at least \(\kappa_{d-1}s^{d-1}\), while the hit measure is at most \(\kappa_{d-1}\). Therefore the hit measures must tend to \(\kappa_{d-1}\). Pass to a Hausdorff-convergent subsequence, for instance by Arzelà–Ascoli on the uniformly Lipschitz radial functions. The limiting \(K\) is still admissible, and its hit measure is at least the limsup: each fixed line missing the compact limit has positive distance from it, so eventually misses every \(K_j\). The limiting \(K\) must be the full unit ball. Otherwise it misses some unit vector \(v\), since it is star-shaped at \(0\). A line through \(v\) perpendicular to \(v\) then misses \(K\), and by compactness a positive-measure open set of slightly inward lines misses \(K\) but meets the unit ball. This contradicts full hit measure. In particular, for the subsequence, \(r_0 B^d\subset K_j\) for any fixed \(s<r_0<1\) and all large \(j\).

## 2. Near the inner ball, outward entries cost little

Fix \(r_0\in(s,1)\), assume \(r_0B^d\subset K\), and fix \(0<\eta\le\eta_0<(r_0-s)\). We show
\[
 \mu\{s<|y|<s+\eta,\ K\cap(y+\mathbb R e)\ \text{disconnected}\}
 \ \le\ C_{d,s,r_0,\eta_0}\eta^2.
 \tag{1}
\]
The surface \(\partial K\) is the Lipschitz radial graph, and at \(\mathcal H^{d-1}\)-almost every \(x\in\partial K\) the local defining function \(F(z)=|z|-\rho(z/|z|)\) is differentiable, with nonzero gradient since the radial derivative is \(1\). Its normalized outward gradient \(\nu\) satisfies \(\nu\cdot x\ge s\): the segment from \(x\) towards the kernel point \(s\nu\) lies in \(K\), so the derivative of \(F\) along it is nonpositive.

For each \(e\), the nonregular part of \(\partial K\) projects to a null set in \(e^\perp\) by Lipschitzness of orthogonal projection. The same is true for points where \(\nu\cdot e=0\), by the area formula with tangential Jacobian \(|\nu\cdot e|\). Thus for almost every line with this direction all crossings are regular and transverse, with sign of entry or exit given by the derivative of \(F\) along the line; also there are finitely many by the area formula. A line of offset \(a=|y|<s+\eta\) contains \(y\) in the interior of \(K\). If its section is disconnected, some component lies apart from the central interval and has an entry when moving away from the foot \(y\) on that half-line. At this entry \(x\), define \(e_{\mathrm{out}}=\operatorname{sgn}(x\cdot e)e\); then \(\nu\cdot e_{\mathrm{out}}<0\).

Put \(r=|x|\in[r_0,1]\) and \(\omega=x/r\). The line has \(\omega\cdot e_{\mathrm{out}}=\sqrt{r^2-a^2}/r\), and the tangent part of \(e_{\mathrm{out}}\) has norm \(a/r\). Since \(\nu\cdot\omega\ge s/r\), Cauchy–Schwarz on the tangent parts gives
\[
 \nu\cdot e_{\mathrm{out}}
 \ \ge\ \frac{s\sqrt{r^2-a^2}-a\sqrt{r^2-s^2}}{r^2}.
\]
Indeed \(c\sqrt{r^2-a^2}-a\sqrt{1-c^2}\) is increasing for \(c\in[0,1]\). The displayed bound vanishes at \(a=s\) and has uniformly bounded \(a\)-derivative on \(r\in[r_0,1],\,a\in[s,s+\eta_0]\). Thus at any such outward entry, the projection Jacobian \(|\nu\cdot e|=-\nu\cdot e_{\rm out}\) is at most \(C\eta\).

At each fixed \(x\), the directions \(e\) whose line through \(x\) has \(s<a<s+\eta\) have spherical measure \(O(\eta)\), uniformly in \(r\in[r_0,1]\). Indeed \(|\omega\cdot e|=\sqrt{1-a^2/r^2}\) varies over an interval of length \(O(\eta)\) in a fixed compact subinterval of \((0,1)\), where the density of the absolute spherical coordinate is bounded, also in \(d=2\). Apply the projection area formula for each \(e\) to count just the outward entries with offsets in this band, then integrate over \(e\). At each \(x\) the integrated Jacobian is at most \(C\eta^2\). The uniform surface area bound from Section 1 gives (1), since a disconnected line in the band has at least one such entry.

Finally all lines in the band hit \(K\), and the band's measure is \(\kappa_{d-1}((s+\eta)^{d-1}-s^{d-1})\ge c_{d,s}\eta\) for fixed \(s>0\). Choose one small fixed \(\eta\) with the error in (1) at most \(c_{d,s}\eta/2\). Every \(K_j\) eventually contains \(r_0B^d\) and therefore has at least \(c_{d,s}\eta/2\) extra connected-hit measure beyond the inner ball. Dividing by at most \(\kappa_{d-1}\) contradicts convergence of the conditional probabilities to \(s^{d-1}\). This proves the uniform strict gap.
