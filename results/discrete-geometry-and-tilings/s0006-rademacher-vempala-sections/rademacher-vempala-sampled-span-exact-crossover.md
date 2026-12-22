# Exact transition for random sections of the Rademacher–Vempala counterexample

**Correction (23 December 2026):** The normalized-column comparison in §1 uses the reciprocal chi radius, \(h'_i=\sqrt m\,h_i/D_i\). The moment argument below is adjusted accordingly. This corrects the identity in (3) and leaves the stated asymptotic scales unchanged.

This companion sharpens the [fixed-proportion sampled-span statement](rademacher-vempala-linear-dimensional-section-failure.md) for the same family, not for arbitrary convexity testers. For \(n\) large, \(0<\kappa_n\le1\), set
\[
 \alpha_n=\tfrac12+\kappa_n/\sqrt n,\qquad
 K_n=\{x: |x|-\alpha_n x_1^2/|x|\le1\},
\]
including the origin. Draw \(k=k_n\to\infty\) independent points uniformly in volume from \(K_n\), let \(E_n\) be their linear span, and put \(d=n-k\ge3\). Define
\[
 M(\kappa)=
 \frac{\int_{\mathbb R}u^2e^{\kappa u^2-u^4/8}\,du}
      {\int_{\mathbb R}e^{\kappa u^2-u^4/8}\,du},
 \qquad M(0)=\sqrt8\,\Gamma(3/4)/\Gamma(1/4).
\]
Then the probability that \(K_n\cap E_n\) is convex satisfies the following.

1. If \(k/n\to\gamma\in(0,1)\) and \(\kappa_n\to\kappa>0\), the probability tends to one for \(\gamma<1/(1+2\kappa M(\kappa))\), and to zero for \(\gamma>1/(1+2\kappa M(\kappa))\).
2. If \(d\to\infty\) and \(d=o(n)\), take \(\kappa_n=\lambda d/n\) for fixed \(\lambda>0\). The probability tends to one for \(2\lambda M(0)<1\), and to zero for \(2\lambda M(0)>1\). The relative volume distance to the nearest convex set is \(\Theta_\lambda((d/n)^{5/2})\).
3. If \(d\ge3\) is fixed, take \(\kappa_n=\lambda/n\). The probability tends to \(\mathbb P(\chi_d^2\ge2\lambda M(0))\). The relative volume distance to the nearest convex set is \(\Theta_\lambda(n^{-5/2})\).

There is no assertion at the equality thresholds in 1–2, or for \(d=1,2\). In particular the near-full-dimensional regimes do not give fixed positive volume-distance counterexamples. The source question is [Rademacher–Vempala, §5](https://www.math.ucdavis.edu/~lrademac/convex.pdf#page=12) and uses two samples; this is a same-family quantitative companion. The known waist examples of Blais–Bommireddi concern segment/hull tests rather than entire sampled linear sections.

## 1. The inverse Gram statistic and its Gaussian comparison

A uniform-volume sample has direction \(t e_1+\sqrt{1-t^2}\,w\), with \(w\) independent uniform on \(S^{n-2}\). The angular latitude density is proportional to
\[
 R_\perp(t)^{n-3}(1-\alpha_n t^2)^{-3},\qquad
 R_\perp(t)^2=(1-t^2)/(1-\alpha_n t^2)^2 .
\tag{1}
\]
Write \(m=n-1\), let \(W\) be the \(m\times k\) matrix of the independent transverse columns \(w_i\), put \(A=(W^\mathsf T W)^{-1}\), and \(h_i=t_i/\sqrt{1-t_i^2}\). Almost surely \(W\) has full column rank. The section plane \(E_n\) is the graph over \(\operatorname{span} W\) of the functional \(Wb\mapsto h^\mathsf T b\), of squared norm \(Q=h^\mathsf T A h\). Hence \(|P_{E_n}e_1|^2=Q/(1+Q)\), by maximizing the ratio of squared axial component to squared whole length along the graph.

For a two-plane whose squared axial projection is \(a^2\), the gauge on its unit circle has tangent Hessian \(1-2\alpha_n a^2+3\alpha_n t^2\), with latitude \(t=a\cos\theta\). This follows from \(g(\theta)=1-\alpha_n a^2\cos^2\theta\) and the planar test \(g+g''\ge0\) for a degree-one homogeneous gauge. Thus the whole section is convex if and only if
\[
 Q\le\frac{\sqrt n}{2\kappa_n}.
\tag{2}
\]
For sufficiency apply the circle test to all two-planes in \(E_n\). For necessity when \(k\ge2\) and (2) fails, choose the two-plane spanned by \(P_{E_n}e_1\) and a perpendicular vector in \(E_n\); its Hessian at latitude zero is negative. The restricted gauge is the Minkowski functional of the section, so failure of gauge convexity means failure of section convexity.

Introduce independent chi radii \(D_i\sim\chi_m\), independent of \(W,h\). Then \(G=W\operatorname{diag}(D_i)\) has independent standard Gaussian entries and is independent of \(h\). With \(h'_i=\sqrt m\,h_i/D_i\), one has
\[
 Q'=(h')^\mathsf T A h'=m h^\mathsf T(G^\mathsf T G)^{-1}h,
 \qquad Q'\mid h\ \stackrel{\rm law}{=}\ m\|h\|^2/\chi^2_d .
\tag{3}
\]
The law follows by right orthogonal invariance to rotate \(h\) to the first column coordinate; then the Schur complement residual is the squared Gaussian length orthogonal to the other \(k-1\) columns, of dimension \(m-k+1=d\).

The normalization does not cost a condition number. Put \(N_0=(h'-h)^\mathsf T A(h'-h)\). Conditional on \(W,h\),
\[
 \mathbb E_D N_0=\operatorname{Var}(\sqrt m/D_i)\sum_i A_{ii}h_i^2+
      (\mathbb E[\sqrt m/D_i]-1)^2 Q .
\]
Both coefficients are \(O(1/m)\). Indeed, putting \(X=D_i^2\sim\chi_m^2\), for \(m>2\) we have
\[
 \mathbb E[(\sqrt m/D_i-1)^2]\le\frac1m\mathbb E[(m-X)^2/X]
 =m\mathbb E[X^{-1}]-1=\frac{2}{m-2},
\]
using \(\mathbb E X=m\) and \(\mathbb E X^{-1}=1/(m-2)\). Here the inequality follows from \((\sqrt m+D_i)^2\ge m\). This controls both the variance and squared bias of \(\sqrt m/D_i\). By latitude sign symmetry and independence,
\(\mathbb E Q=\mathbb E\sum_i A_{ii}h_i^2=k\,\mathbb E h_i^2\,\mathbb E A_{ii}\).
Here \(A_{ii}\) is the inverse squared residual of \(w_i\) against the other columns. The residual squared has beta law \(\mathrm{Beta}(d/2,(k-1)/2)\) by spherical rotation invariance, so \(\mathbb E A_{ii}=(m-2)/(d-2)\). The latitude estimate below gives \(\mathbb E h_i^2=O(n^{-1/2})\). Consequently \(\mathbb E Q=O(k\sqrt n/d)\), \(\mathbb E N_0=O(k/(d\sqrt n))\) uniformly for \(d\ge3\). The \(A\)-norm Cauchy–Schwarz inequality now gives
\[
 \mathbb E|Q-Q'|\le2\sqrt{\mathbb E Q\,\mathbb E N_0}+\mathbb E N_0
                         =o(k\sqrt n/d).
\tag{4}
\]

## 2. Latitude moments and the detection threshold

From (1) and the identity
\[
 R_\perp(t)^2-1=\frac{(2\alpha_n-1)t^2-\alpha_n^2 t^4}
                         {(1-\alpha_n t^2)^2},
\]
on rescaling \(t=n^{-1/4}u\) the unnormalized density converges locally uniformly to \(e^{\kappa u^2-u^4/8}\) when \(\kappa_n\to\kappa\). Its uniform upper envelope is \(C e^{C u^2-c u^4}\), and its rescaled integral is bounded below by testing \(|u|\le1\). For the second and fourth moments of \(n^{1/4}h_i\), use this envelope times powers of \(|u|\) on \(|t|\le1/2\). On \(|t|>1/2\), factor \(R_\perp^4=(1-t^2)^2/(1-\alpha_n t^2)^4\) out of the density, canceling the worst denominator from \(h_i^4\); the remaining power \(R_\perp^{n-7}\) is exponentially small there. Polynomial rescaling factors are harmless. Thus the second and fourth moments converge to the corresponding moments of the limit density. Independence and Chebyshev imply \(\|h\|^2/(k/\sqrt n)\to M(\kappa)\) in probability.

For \(d\to\infty\), (3)–(4) and \(\chi_d^2/d\to1\) show \(Q/(k\sqrt n/d)\to M(\kappa)\) in probability. Divide (2) by that same scale: the threshold is \(d/(2\kappa_n k)\), tending to \((1-\gamma)/(2\kappa\gamma)\) in 1 and \(1/(2\lambda)\) in 2. In fixed \(d\), the normalized \(Q\) converges in law to \(d M(0)/\chi^2_d\), while the threshold tends to \(d/(2\lambda)\). This law is continuous, proving 3.

## 3. Relative volume distance in the shrinking-waist regime

Here \(\kappa_n\to0\). The section at height \(z=x_1\) is a transverse Euclidean ball of squared radius
\[
 R_n(z)^2=1+(2\alpha_n-1)z^2-
         \frac{4\alpha_n^2 z^4}{(1+\sqrt{1+4\alpha_n z^2})^2}
 \quad (|z|\le 1/(1-\alpha_n)).
\]
Write \(u=n^{1/4}z\), \(D_n(u)=R_n(n^{-1/4}u)^{n-1}\), zero off the support. Its integral tends to \(\int e^{-u^4/8}\,du\) by the exact quadratic/quartic formula and the uniform envelope \(e^{C u^2-cu^4}\). Putting \(u=\sqrt{\kappa_n}v\) gives more precisely
\[
 D_n(\sqrt{\kappa_n}v)
   =1+\kappa_n^2(v^2-v^4/8)+o(\kappa_n^2)
\tag{5}
\]
uniformly on compact \(v\)-sets: the exact quadratic and quartic terms of \(R_n^2\) both have scale \(\kappa_n^2/n\), and the quartic coefficient tends to \(1/4\). This proves the required relative expansion even when \(\kappa_n=\lambda/n\).

For the lower bound choose fixed \(v\)-bands about \(\pm2\) where the polynomial in (5) exceeds \(7/4\), and about zero where it is at most \(1/4\). The two outer bands in \(u\) then have length comparable to \(\sqrt{\kappa_n}\) and normalized slice volume at least \(1+\tfrac32\kappa_n^2\), while the central band has normalized volume at most \(1+\tfrac12\kappa_n^2\). Normalize all physical slice volumes by \(|B_2^{n-1}|\). If a convex competitor differed in physical volume by less than a sufficiently small constant times \(|B_2^{n-1}| n^{-1/4}\kappa_n^{5/2}\), average its slice volumes in each outer band to select two individual slices at least \(1+\kappa_n^2\) in normalized volume. Brunn–Minkowski makes every intermediate slice at least that large, even in dimension \(n-1\) (use the minimum of the two volume roots). The central band already forces an excess of order \(|B_2^{n-1}|n^{-1/4}\kappa_n^{5/2}\), a contradiction. Lower-dimensional competitors have zero volume, and full-dimensional unbounded convex competitors have infinite volume, so these cause no exception.

For the upper bound the positive maximum of \(R_n\) occurs at
\(z_*^2=(2\alpha_n-1)/[4\alpha_n(1-\alpha_n)^2]\), hence \(n^{1/4}z_*=(2+o(1))\sqrt{\kappa_n}\). Replace the radius by \(R_n(z_*)\) between \(-z_*,z_*\), leaving it unchanged on the rest of its original height domain. On the outside pieces,
\[
 (R_n^2)''=2\alpha_n/(1+4\alpha_n z^2)^{3/2}-2(1-\alpha_n)\le0
 \quad (|z|\ge z_*),
\]
and the outer first derivatives vanish at the joins, so the new radius is concave on the full height domain. The resulting body of ball fibers is convex. Its added volume is \(O(|B_2^{n-1}|n^{-1/4}\kappa_n^{5/2})\) by (5) on the filling band. Finally \(|K_n|=|B_2^{n-1}|n^{-1/4}\int D_n\), proving the stated relative \(\Theta(\kappa_n^{5/2})\) bounds.
