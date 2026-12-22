# Five exact stable bridge, excursion, and largest-jump tail equivalents

[Igor Kortchemski, *Sub-exponential tail bounds for conditioned stable Bienaymé–Galton–Watson trees*, PTRF 168 (2017), §5 pp. 36–37](https://igor-kortchemski.perso.math.cnrs.fr/articles/uniformbounds.pdf#page=36) asks for five asymptotics as \(u\to\infty\): the small bridge supremum, both tails of the excursion supremum, and both tails of the largest jump. This proves an exact equivalent, including every leading constant and power, in each of those five cases for \(1<\alpha<2\). [Dort–Goldschmidt–Miermont, *A large deviation principle for the excursion of an \(\alpha\)-stable Lévy process*, 2024, Corollary 1.6](https://www.stats.ox.ac.uk/~goldschm/LDPstable.pdf#page=5) already gives the exact **logarithmic** rate of the large excursion supremum; the equivalent below gives its previously missing polynomial prefactor and multiplicative constant. Kortchemski's Theorem 12 and Corollary 13 already give the large bridge supremum, not one of the five solved here.

Normalize the spectrally positive stable \(X\) by \(\mathbb E e^{-zX_t}=e^{tz^\alpha}\) for \(z\ge0\). Put \(\beta=1/\alpha\), \(c=1/\Gamma(-\alpha)\) (so the positive Lévy density is \(c y^{-1-\alpha}\)), and \(p_*=p_1(0)=\beta/\Gamma(1-\beta)\). Let \(M\) be the supremum of its unit bridge, \(R\) the supremum of its normalized unit excursion, and \(J\) its largest jump under either law. Let \(\rho\) be the smallest positive root of \(E_{\alpha,\alpha}(-\rho)=0\), where \(E_{\alpha,\alpha}(z)=\sum_{n\ge0}z^n/\Gamma(\alpha n+\alpha)\). Define
\[
 K(\theta)=c\int_0^1(e^{\theta y}-1-\theta y)y^{-1-\alpha}dy
                -c\theta/(\alpha-1),\qquad
 \eta=\arg\min_{\theta\in\mathbb R}K(\theta)>0,
 \qquad
 \Lambda=c/\alpha-K(\eta).
\]
Then as \(a\downarrow0\),
\[
 \begin{split}
 \mathbb P(M\le a)&\sim a^\alpha/\Gamma(\alpha),\\
 \mathbb P(R\le a)&\sim (\alpha\rho/p_*)a^{-1-\alpha}e^{-\rho a^{-\alpha}},\\
 \mathbb P(J\le a)&\sim
    \frac{a^{\alpha/2-1}}{p_*\sqrt{2\pi K''(\eta)}} e^{-\Lambda a^{-\alpha}} .
 \end{split}
 \tag{1}
\]
As \(a\to\infty\), put \(s=(a/\alpha)^{\alpha/(\alpha-1)}\). Then
\[
 \begin{split}
 \mathbb P(R>a)&\sim
   \frac{c}{p_*\sqrt{2\pi(1-\beta)}}a^{-\alpha}s^{\beta-3/2}
                  e^{-(\alpha-1)s},\\
 \mathbb P(J>a)&\sim \alpha^{-2}
   \frac{c}{p_*\sqrt{2\pi(1-\beta)}}a^{-\alpha}s^{\beta-3/2}
                  e^{-(\alpha-1)s}.
 \end{split}
 \tag{2}
\]
Strict/non-strict threshold variants have the same equivalents. Also \(\mathbb E R=(1-\beta)/p_*\) and \(\mathbb E M=\mathbb E R/2\); a separate general moment question is not needed for (1)–(2).

## 1. Killed bridge diagonals and scale-function trace

By Vervaat's transform (e.g. Kortchemski Remark 14), \(R\) is the range of the unit bridge and the largest jump is invariant under that cyclic shift. By stable scaling the duration-\(t\) bridge range has law \(t^\beta R\). We can use the spectrally negative dual \(Y=-X\) for the killed bridges; its Laplace exponent is \(z^\alpha\), the range is unchanged, and staying positive for \(Y\) started at \(a\) corresponds to keeping the original bridge below \(a\). Write \(W_q(b)=b^{\alpha-1}E_{\alpha,\alpha}(q b^\alpha)\) for \(b>0\), zero for \(b\le0\). Its Laplace transform in \(b\) for large real transform parameter \(z\) is \((z^\alpha-q)^{-1}\), by the defining series. In particular \(\partial_q W_q=W_q*W_q\).

The two-sided killed resolvent of \(Y\) in \((0,a)\) is
\[
 u_a^{(q)}(x,y)=W_q(x)W_q(a-y)/W_q(a)-W_q(x-y)
 \quad(0<x,y<a).
 \tag{3}
\]
This is the standard scale-function identity, recalled in [Lambert (2000), *Completely asymmetric Lévy processes confined in a finite interval*, §2, equation (6)](https://numdam.org/item/AIHPB_2000__36_2_251_0.pdf#page=5) and [Kuznetsov–Kyprianou–Rivero, *The theory of scale functions for spectrally negative Lévy processes*, Theorem 2.7](https://purehost.bath.ac.uk/ws/portalfiles/portal/9893933/Kyprianou_Levy_processes_2012.pdf#page=27). Killing on the positive half-line gives \(u_+^{(q)}(x,y)=e^{-q^\beta y}W_q(x)-W_q(x-y)\), also obtained from (3) by sending the upper endpoint to infinity, using \(W_q(b)\sim \beta q^{\beta-1}e^{b q^\beta}\) for \(q>0\) (shown below). Since \(W_q(0)=0\), the half-line diagonal is \(e^{-q^\beta x}W_q(x)\), and the integrated interval diagonal is \(\partial_q\log W_q(a)\).

For clarity the killed kernel diagonal equals unrestricted density at displacement zero times the survival probability of the bridge from \(x\) to \(x\). The bridge Markov formula at times \(v<t\), or its stopped version first on \(\{\tau<t-\epsilon\}\) and then \(\epsilon\downarrow0\), gives this from Hunt's killed kernel formula. At an interior equal endpoint the bridge has no terminal jump, so no ambiguity at the endpoint. For fixed starting point this killed kernel has a continuous version in the interior terminal point by Hunt's formula: the exit position is uniformly away from a compact set of interior terminal points, and \(p_s(z)\) is bounded uniformly for \(s\) in a bounded interval and \(z\) away from zero, by stable scaling and the stable density tails. The resolvent inherits this continuity by \(\sup_z p_t(z)\le C t^{-\beta}\) and \(\beta<1\). These choices justify using (3) on the diagonal, not an arbitrary almost-everywhere version.

Translating the whole bridge by its start \(x\), the Lebesgue length of \(x\in(0,a)\) for which it stays within \((0,a)\) is exactly \((a-t^\beta R)_+\); choices of strict endpoints do not change this length. Thus, writing \(P_t^{(0,a)}\) for the killed semigroup, we have
\[
 {\rm Tr}\,P_t^{(0,a)}=p_* t^{-\beta}\mathbb E[(a-t^\beta R)_+],
 \qquad
 \int_0^\infty e^{-qt}{\rm Tr}\,P_t^{(0,a)}dt=\partial_q\log W_q(a).
 \tag{4}
\]
Indeed on the bounded interval \(P_{t/2}^{(0,a)}\) is Hilbert–Schmidt by its bounded density, so the trace of its square is the integral of the product kernels over the two positions, or the time-\(t\) diagonal by Chapman–Kolmogorov. The latter identity holds also at the diagonal by interior terminal-point continuity. Nonnegativity justifies exchanging Laplace and spatial integrals.

## 2. Two lower tails: small bridge supremum and small excursion supremum

For the small bridge supremum let \(f(t)\) be the half-line killed diagonal at \(x=1\). The half-line resolvent gives
\[
 U(q)=\int_0^\infty e^{-qt}f(t)dt=e^{-q^\beta} W_q(1),\qquad
 U(0)-U(q)\sim q^\beta/\Gamma(\alpha)\quad(q\downarrow0).
\]
The term \(O(q)\) from \(W_q(1)\) is negligible versus \(q^\beta\). Transforming the tail integral \(\int_t^\infty f(v)dv\) gives \((U(0)-U(q))/q\); Karamata and then the monotone density theorem imply
\[
 f(t)\sim \frac{\beta}{\Gamma(\alpha)\Gamma(1-\beta)}t^{-1-\beta}.
\]
The required ultimate monotonicity of the **diagonal itself**, not generally automatic for a nonsymmetric killed semigroup, follows here from scaling: \(f(t)=p_*t^{-\beta}\) times the unit bridge's probability of staying below \(t^{-\beta}\), both factors nonincreasing in \(t\). Hence scaling gives the first line of (1). The constant \(p_*=\beta/\Gamma(1-\beta)\) is given, for instance, in the normalization of Kortchemski Theorem 12, or by Fourier inversion. If needed, sandwich the CDF between the half-line survival probabilities at \(a\) and \((1+\epsilon)a\), and then let \(\epsilon\downarrow0\).

For the small excursion supremum, we need the large-time trace of the unit-interval killed semigroup:
\[
 {\rm Tr}\,P_t^{(0,1)}\sim e^{-\rho t}\qquad(t\to\infty).
 \tag{5}
\]
Here are details ensuring the constant is one despite non-self-adjointness. [Lambert, Theorem 2.1 and the stable example immediately below, journal p. 255](https://numdam.org/item/AIHPB_2000__36_2_251_0.pdf#page=6) gives \(\rho>0\) as the first positive root of \(W_{-\rho}(1)=0\), positive right/left invariant densities for rate \(\rho\), and, for every starting point, weak convergence of \(e^{\rho t}P_t^{(0,1)}(x,\cdot)\) to the positive rank-one kernel (its \(\rho\)-positive result from Bertoin). The left function \(\ell>0\) is \(W_{-\rho}(1-\cdot)\). For \(Q=P_1^{(0,1)}\), any eigenvalue \(z\ne0\) with eigenfunction \(u\) satisfies \(Q|u|\ge |z||u|\); integrating against \(\ell\) gives \(|z|\le e^{-\rho}\). The killed semigroup is strong Feller on the interior: uniformly on compact interior subintervals, \(P_t^{(0,1)}f\) for bounded \(f\) is approximated as \(\epsilon\downarrow0\) by unrestricted \(P_\epsilon(P_{t-\epsilon}^{(0,1)}f)\) with the inner function extended by zero, with error at most \(\|f\|_\infty\mathbb P_x(\tau\le\epsilon)\to0\) uniformly there. The unrestricted convolution is continuous by translation in \(L^1\). Boundedness of the kernel gives \(Q:L^2\to L^\infty\); hence nonzero generalized eigenvectors have continuous bounded representatives by applying \(Q^2\) and using its invertibility on their finite root space. Lambert's weak limit on such test functions shows that the only peripheral eigenvalue is \(e^{-\rho}\), its eigenspace is one-dimensional, and there cannot be a Jordan chain there (otherwise \(e^{\rho m}Q^m u(x)\) for a generalized eigenvector contains a nonzero polynomial term at some interior \(x\)). Compactness gives a gap in modulus, and the spectral projection \(\Pi\) has trace 1. For \(t=m+b\) with \(1\le b\le2\) use the operator-norm estimate on \(Q^m-e^{-\rho m}\Pi\) and uniformly bounded trace norm of \(P_b^{(0,1)}\) (the Hilbert–Schmidt product). This proves (5), even with exponentially smaller error.

By (4) and stable scaling,
\[
 G(a):=\mathbb E[(a-R)_+]=p_*^{-1}{\rm Tr}\,P_{a^{-\alpha}}^{(0,1)}
        \sim p_*^{-1}e^{-\rho a^{-\alpha}}.
\]
Use the backward and forward convex difference quotients at \(a\) with increment \(h=\epsilon a^{\alpha+1}\) to bracket the left/right derivatives \(\mathbb P(R<a)\) and \(\mathbb P(R\le a)\). The translated-equivalent ratios are \(G(a\pm h)/G(a)\to e^{\pm\epsilon\alpha\rho}\) for fixed \(\epsilon\), so letting \(\epsilon\downarrow0\) gives the second line of (1).

## 3. Large excursion supremum: a uniform Hankel expansion and the exact saddle

For complex \(q\) in a fixed sector \(|\arg q|\le\pi/2+\delta\) with \(\delta>0\) small, the scale-function inverse Laplace formula has the expansion
\[
 W_q(a)=\beta q^{\beta-1} e^{a q^\beta}
             -c a^{-\alpha-1}q^{-2}
             +O_\alpha(a^{-2\alpha-1}|q|^{-3}).
 \tag{6}
\]
We give the uniform estimate needed for inversion. Invert \((z^\alpha-q)^{-1}\) along a vertical contour to the right of its poles, with the principal power. Deform to the two rays \(z=re^{\pm i\phi}\), lower ray inbound, upper outbound, with \(\phi>\pi/2\) and \(\pi/2+\delta<\alpha\phi<3\pi/2-\delta\); choose \(\delta,\phi\) small enough around these inequalities also to have \((\pi/2+\delta)/\alpha<\pi/2\). Only the pole \(z=q^\beta\) is crossed. The horizontal connecting tails vanish by \(\alpha>1\) and the decay of \(e^{a\Re z}\) to the left, while the origin indentation vanishes since \(q\ne0\). On the rays \(|z^\alpha-q|\ge c_\alpha'(|z|^\alpha+|q|)\). Expand
\[
 (z^\alpha-q)^{-1}=-q^{-1}-z^\alpha q^{-2}
                       + z^{2\alpha}/[q^2(z^\alpha-q)] .
\]
The first term integrates to zero, the second is \(-a^{-\alpha-1}q^{-2}/\Gamma(-\alpha)\) by the Hankel integral, and the last is bounded by \(C|q|^{-3}\int_0^\infty e^{-c'a r}r^{2\alpha}dr\). This proves (6); the remainder has \(q\)-derivative \(O(a^{-2\alpha-1}|q|^{-4})\) on the closed right half-plane away from zero by Cauchy's estimate in the slightly wider sector.

Time-reversal of increments of the bridge makes its negative infimum equidistributed with its supremum. The upper tail of the latter from Kortchemski Corollary 13 in particular gives \(\mathbb E R<\infty\). Let \(F_t(a)=p_*t^{-\beta}\mathbb E[(t^\beta R-a)_+]\). By (4),
\[
 \mathcal L_tF_t(a)(q)
 =\partial_q\log W_q(a)-a\beta q^{\beta-1}+p_*\mathbb E R/q.
\]
As \(a\to\infty\) this transform tends to zero by domination by the constant \(p_*\mathbb E R\) before time-Laplace integration. The logarithmic derivative of the first term in (6) is \(a\beta q^{\beta-1}+(\beta-1)/q\). Thus \(\mathbb E R=(1-\beta)/p_*\) (and \(\mathbb E M=\mathbb E R/2\)). Consequently the transform is exactly the logarithmic derivative of \(W_q(a)/(\beta q^{\beta-1}e^{a q^\beta})\). By (6), differentiation on the right half-plane gives
\[
 \mathcal L_t F_t(a)(q)=c\,a^{-\alpha}q^{-2} e^{-a q^\beta}(1+O(s^{-1}))
 \quad\text{for }\Re q=s,\qquad
 s=(a/\alpha)^{1/(1-\beta)}.
 \tag{7}
\]
Uniformity follows by writing the ratio as \(1+w(q)\), where the leading \(w\) is \(-\alpha c a^{-\alpha-1}q^{-1-\beta}e^{-a q^\beta}\); its differentiated exponential term is exactly the term in (7). The other derivative and the algebraic relative error are \(O((a|q|^\beta)^{-1})+O((a^\alpha|q|)^{-1})\), and \(a|q|^\beta\ge\alpha s\). The denominator \(1+w\) is uniformly close to 1. The equality of the transform initially on real \(q>0\) extends analytically to the large right sector in use. The resulting vertical integral is absolutely convergent, and Fourier inversion of \(e^{-st}F_t(a)\), continuous at \(t=1\), justifies the Bromwich inversion there.

Write \(q=s+iv\). The exponent \(q-aq^\beta\) has stationary point at \(s\) since \(a\beta s^{\beta-1}=1\); its value there is \(-(\alpha-1)s\). For real \(u\), \(\Re(1+iu)^\beta-1\ge c_\beta\min(u^2,|u|^\beta)\): this follows from its positive quadratic expansion at zero, strict increase for \(u>0\) by differentiation, and the \(\cos(\pi\beta/2)|u|^\beta\) asymptotic. Thus the absolute vertical integrand away from \(v=0\) has the extra factor \(\exp[-c s\min((v/s)^2,|v/s|^\beta)]\). In the central region \(v=\sqrt{s}\,w\), the exponent difference tends to \(-(1-\beta)w^2/2\) and \(q^{-2}\sim s^{-2}\). The bound just given dominates this Gaussian calculation on \(|v|\le s\), and gives exponentially negligible tail \(|v|>s\). Hence (7) gives
\[
 \mathbb E[(R-a)_+]\sim
   \frac{c}{p_*\sqrt{2\pi(1-\beta)}}a^{-\alpha}s^{-3/2} e^{-(\alpha-1)s}.
 \tag{8}
\]
Finally the derivative of \((\alpha-1)s\) in \(a\) is \(s^\beta\). For \(F(a)=\mathbb E[(R-a)_+]\), the ratios at \(a\pm\epsilon s^{-\beta}\) in (8) tend to \(e^{\mp\epsilon}\). Bracket \(\mathbb P(R>a)\) and \(\mathbb P(R\ge a)\) by the negative forward/backward difference quotients and take \(\epsilon\downarrow0\). This multiplies (8) by \(s^\beta\), giving the first line of (2) with exactly the logarithmic constant previously obtained by the LDP.

## 4. Largest jumps: truncation and Palm

The fixed-time largest-jump CDF was already given by Janson (2012), formula (19.97), as reproduced in [Curien–Kortchemski, *Random stable looptrees*, Remark 3.11](https://igor-kortchemski.perso.math.cnrs.fr/articles/looptrees.pdf#page=20). Equation (9) is its truncation-law form; the new results here are its exact small-tail equivalent and the large-tail equivalent below. The largest-jump mean is also prior (their Proposition 3.10).

Let \(Z^{(a)}\) be \(X\) with all jumps larger than \(a\) subtracted as a raw compound Poisson component. It is independent of that component. A bridge disintegration before any \(t<1\), and then \(t\uparrow1\), gives
\[
 \mathbb P(J\le a)=e^{-c a^{-\alpha}/\alpha} p^{Z^{(a)}}_1(0)/p_* .
 \tag{9}
\]
In fact the conditional bridge probability of no such jump before \(t\) is \(e^{-t c a^{-\alpha}/\alpha}\mathbb E[p_{1-t}(-Z_t^{(a)})]/p_*\). The truncated process has continuous bounded densities for positive times by Fourier inversion; their high-frequency damping follows already from its unchanged small-jump Lévy density. This gives uniform density convergence \(p_t^{Z^{(a)}}\to p_1^{Z^{(a)}}\) as \(t\uparrow1\), and \(p_{1-t}\) is an approximate identity. The bridge has no jump at its terminal time, proving (9).

Stable scaling gives \(Z_1^{(a)}\overset d=aZ_{a^{-\alpha}}^{(1)}\). The cumulant of \(Z_1^{(1)}\) is exactly \(K(\theta)\) above, by compensating the retained jumps and subtracting the mean drift of the removed jumps. The derivative starts negative at zero and increases strictly to infinity, giving \(\eta>0\), \(K(\eta)<0\), and \(K''(\eta)>0\). Exponential tilting by \(\eta\) makes the mean zero, variance \(K''(\eta)\) per unit time, and multiplies the density at zero at time \(t\) by \(e^{-tK(\eta)}\). Fourier inversion at zero gives for the tilted density \((2\pi t K''(\eta))^{-1/2}(1+o(1))\) as \(t\to\infty\): near frequency zero use the quadratic cumulant expansion; off zero the real part is strictly negative, and at large frequencies the retained small-jump density \(c e^{\eta y}y^{-1-\alpha}\) gives a bound \(-C|\xi|^\alpha\). Substituting \(t=a^{-\alpha}\) in (9) proves the third line of (1).

For the other tail let \(N_a\) count jumps above \(a\) of the unit bridge. The Poisson Palm identities give
\[
 \begin{split}
 \mathbb E N_a&=\frac{c}{p_*}\int_a^\infty y^{-1-\alpha}p_1(-y)\,dy,\\
 \mathbb E(N_a)_2&=\frac{c^2}{p_*}
       \int_a^\infty\int_a^\infty y^{-1-\alpha}z^{-1-\alpha}p_1(-y-z)\,dy\,dz .
 \end{split}
\]
One verification is to use the bridge density \(p_{1-t}(-X_t)/p_*\) on the pre-\(t\) process, the usual one- and two-mark Poisson formulas there, and then \(t\uparrow1\) by monotone convergence; the factors \(t,t^2\) tend to one. The stable left-density asymptotic, in the same normalization as Kortchemski's proof of Corollary 13, is
\[
 p_1(-a)\sim \frac{\theta^{1-\alpha/2}}{\sqrt{2\pi\alpha(\alpha-1)}}
             e^{-(\alpha-1)\theta^\alpha},\qquad
 \theta=(a/\alpha)^{1/(\alpha-1)}=s^\beta.
\]
The double integral is exponentially smaller than the single integral since \(y+z\ge2a\). The endpoint Laplace estimate for the single integral is \(a^{-1-\alpha}p_1(-a)/\theta\), as the derivative of its exponent is \(\theta\); equivalently make the substitution \(v=(y/\alpha)^{\alpha/(\alpha-1)}\) and use the incomplete-gamma tail. Since \(\mathbb E N_a-\frac12\mathbb E(N_a)_2\le\mathbb P(N_a\ge1)\le\mathbb E N_a\), substitution and \(a=\alpha s^{1-\beta}\) give the second line of (2). The jump threshold has no atoms by the one-mark formula applied to a singleton size. Airy/Brownian limits at \(\alpha=2\) for the continuous suprema are classical and are not new assertions here; the jump statements are strictly \(1<\alpha<2\).

**Priority.** The standard scale resolvent and principal root are credited to the above literature, and the large-excursion log rate is credited to Dort–Goldschmidt–Miermont. Searches around the named §5 questions, stable bridge range/trace, small maximum and largest-jump truncation did not find these five equivalents or the large-tail factor \(\alpha^2\). The novelty claimed is the explicit tail equivalents, not their previously known partial/log bounds, nor an assertion that all moment questions have an elementary closed form.
