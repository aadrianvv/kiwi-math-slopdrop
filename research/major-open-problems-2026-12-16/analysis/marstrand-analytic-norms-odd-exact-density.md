# Odd-dimensional exact-density rectifiability for real-analytic positively curved norms

Companion to [*Marstrand's integer-density theorem for positively curved real-analytic norms*](marstrand-density-analytic-curved-norms.md). Use the same hypotheses on \(K,N\).

**Theorem.** Fix a positive odd integer \(k\le d\). Let \(E\) be a measurable set of points of a Radon measure \(\mu\) such that at every \(x\in E\) there exist \(c(x)\in(0,\infty)\) and \(r_x>0\) with \(\mu(B_N(x,r))=c(x)r^k\) for every \(0<r<r_x\). Then \(\mu\llcorner E\) is \(k\)-rectifiable, in fact carried by countably many smooth \(k\)-submanifolds. Moreover, if \(k<d\), every globally \(k\)-uniform measure for \(N\) has support contained in the zero set of a nonzero polynomial of degree bounded in terms of \(K,k\).

This is exact local density, not merely a positive finite density limit. For a measure with the latter and odd exponent \(k\), this theorem applies to its uniform tangents and gives at least one flat tangent at almost every density point; it does not show that all tangents are flat or prove the resulting all-density rectifiability conjecture. The Euclidean and polynomial-power analytic variety predecessor is [Kirchheim–Preiss (2002)](https://doi.org/10.7146/math.scand.a-14367). [Lorent (2003)](https://doi.org/10.1112/S0024611502013710) treats a different exact-local-density cube model. The earlier general benchmark is [De Lellis (2008), Conjecture 10.12](https://www.math.ias.edu/delellis/sites/math.ias.edu/delellis/files/Delellis_note136_corrected.pdf#page=116).

## 1. Odd boundary logarithm

If \(m>k\) and \(N\) belongs to the main theorem's class in dimension \(m\), no nonzero positive \(k\)-homogeneous measure \(\lambda\) has constant translated-ball mass \(G(x)=\lambda(x+K)\) on \(\operatorname{int}K\). The proof is exactly the main note's inward-normal average, with one change in the scalar model. Its spherical density is \(c_m f(u)\), \(f(u)=(1-u^2)^{(m-3)/2}\), and the model term is
\[
\frac1{2k}+\frac{c_m}{k}\int_0^\delta f(u)\,du+
\frac{c_m}{k}\delta^k\int_\delta^1u^{-k}f(u)\,du .
\]
The Taylor term of degree \(k-1\) in \(f\) gives the coefficient \((c_m/k)(-1)^{(k-1)/2}\binom{(m-3)/2}{(k-1)/2}\) of \(\delta^k\log(1/\delta)\), multiplied by the positive mass of the angular polar measure. It is nonzero: if \(m\) is odd then \((k-1)/2\le(m-3)/2\), and if \(m\) is even the upper binomial argument is nonintegral. Lower Taylor terms give only polynomials and \(O(\delta^k)\). In the error integrals from main §3, expand through order \(k-1\): the \(O(r)\) derivative bound yields \(O(\delta^k)\) since the remaining radial integral has exponent zero. The part \(r<2\delta\) is \(O(\delta^{k+1/2})\), as before, and the far part is smooth. Thus no other term can cancel the nonzero logarithm. The estimate uses only the geometry and positive finite angular measure, with no assumption of uniformity of \(\lambda\).

Fix once and for all a smooth nonzero \(\eta\ge0\) supported in \((1,2)\), and set \(\phi(s)=\int_s^\infty\eta(v)\,dv\). Write \(\Phi_{t,\nu}(z)=\int\phi(N(z-y)/t)d\nu(y)\). Main §2 shows that if every positive-order derivative of \(\Phi_{1,\lambda}\) vanishes at zero, then \(G\) is constant on the interior, because \(\Phi_{1,\lambda}(z)=\int\eta(t)t^k G(z/t)dt\) and each radial scale moment is positive. This is impossible in dimension \(>k\).

## 2. Exact local densities: successive smooth level sets

By countable union take the part \(E_j\) where the exact local identity holds for all \(r<1/j\); it is measurable (test rational radii and use squeezing, with \(c(x)\) the small-radius limit). For \(\nu\) any Radon measure put
\[
F_{t,\nu}(z)=t^{-k}\Phi_{t,\nu}(z)-(2t)^{-k}\Phi_{2t,\nu}(z).
\]
For \(4t<1/j\), \(F_{t,\mu}\) vanishes on \(E_j\) regardless of the dependence of \(c(x)\) on \(x\). This follows by layering over balls with the weights \(\eta\). The functions \(F_{t,\nu}\) are smooth since the kernel is constant near zero; on \(t>0\) their derivatives are jointly continuous in \((t,z)\).

Suppose a portion of \(E_j\) lies in a smooth embedded \(m\)-manifold \(M\), \(m>k\); use any of its countably many coordinate charts. Take \(x\) a \(\mu\)-density point of \(E_j\cap M\) on this chart, and choose local coordinates \(g(0)=x\) with \(L=Dg(0)\) identifying \(\mathbb R^m\) with the tangent plane \(V=T_xM\). We claim that for at least one rational \(0<t<1/(4j)\) some positive-order derivative of \(F_{t,\mu}\circ g\) is nonzero at \(0\).

If not, all these jets vanish for every real \(0<t<1/(4j)\) by continuity. For \(r\downarrow0\) let \(\mu_r=r^{-k}(y\mapsto(y-x)/r)_\#\mu\) and \(g_r(u)=(g(ru)-x)/r\). Choose a vague tangent subsequence \(\nu\) using the finite positive density at \(x\); its centered masses at all radii are \(c(x)s^k\). This follows by sandwiching with slightly larger and smaller radii under weak convergence. The tangent is supported in \(V\): in any fixed blow-up window the rescaled chart approaches \(V\), while the normalized mass outside \(E_j\cap M\) tends to zero by Euclidean differentiation and \(\mu(B_{\rm Eucl}(x,Cr))=O(r^k)\). Since \(g_r\to L\) smoothly locally and
\[
F_{t,\mu_r}(g_r(u))=F_{rt,\mu}(g(ru)),
\]
all positive-order derivatives at zero of \(F_{t,\nu}\circ L\) vanish for every fixed \(t>0\). Passing these derivatives to the limit uses only compactly supported smooth kernel tests and the converging finite jets of \(g_r\). Recenter the chart for this argument if the original chart at \(x\) has a different parameter origin; vanishing of all positive-order derivatives is invariant under a smooth coordinate change.

View \(\nu\) on \(V\) with the restricted norm, which remains positively curved and analytic. For all normalized dilations of \(\nu\) the identities for all \(F_t\) persist by scaling. Log-Cesàro averaging as in main §1 gives a nonzero \(k\)-homogeneous \(\lambda\) on \(V\) with the same identities, preserving them by compact derivative tests. In particular for \(|\gamma|\ge1\),
\[
0=D^\gamma F_{1,\lambda}(0)
=(1-2^{-|\gamma|})D^\gamma\Phi_{1,\lambda}(0).
\]
This contradicts §1, proving the claim.

For each fixed rational scale and each order \(q\ge1\), consider the stratum of chart points at which \(F_{t,\mu}\circ g\) has first nonzero derivative of order \(q\). On this stratum all derivatives of order \(q-1\) vanish; for \(q=1\) the value vanishes because we are restricting to \(E_j\). If a chosen nonzero derivative has the form \(\partial_\ell\partial^\beta\) with \(|\beta|=q-1\), the point lies on the regular smooth zero level of \(\partial^\beta(F_{t,\mu}\circ g)\). The choices of scales, multiindices, coordinates and charts are countable, so almost all of \(E_j\cap M\) lies on countably many smooth \((m-1)\)-submanifolds. Repeat this step, starting with \(\mathbb R^d\), and stop at \(m=k\). Finite local upper \(k\)-density implies \(\mu\llcorner E\ll\mathcal H^k\) by countably decomposing a uniform radius and an upper mass bound and using Hausdorff covers centered on the corresponding subset. This proves rectifiability.

In the positive finite density-limit setting (not local exactness), at almost every \(x\) the normalized tangent family consists of uniform measures and is closed under normalized dilations and recentering at support points; see [Del Nin–Merlo, Propositions 2.11–2.12](https://arxiv.org/html/2508.15400v1#S2.SS3). The theorem above makes each such tangent \(k\)-rectifiable. Take a flat blow-up at a typical point of one of them and use these closures to obtain one flat tangent of the original measure at \(x\). This is not the all-flat conclusion needed in the Marstrand–Mattila criterion.

## 3. A polynomial containing each globally uniform support

Let \(\nu\) be globally normalized \(k\)-uniform, \(0\in S=\operatorname{supp}\nu\), and \(\nu_r=r^{-k}(y\mapsto y/r)_\#\nu\). A log-average of the large dilates yields a \(k\)-homogeneous \(\lambda\) with centered ball normalization. By §1, some positive-order \(j\) derivative of \(\Phi_{1,\lambda}\) does not vanish at zero. Since the derivative is a compact test and \(\lambda\) is the limit of those averages, there are arbitrarily large \(r\) along which this same derivative of \(\Phi_{1,\nu_r}\) has absolute value bounded below. For each fixed \(x\in S\), uniformity implies \(\Phi_{1,\nu_r}(x/r)=\Phi_{1,\nu_r}(0)\); hence
\[
0=\sum_{1\le|\gamma|\le j}\frac{D^\gamma\Phi_{1,\nu_r}(0)}{\gamma!\, r^{|\gamma|}}x^\gamma
+O_x(r^{-j-1}).
\]
The derivative remainder is uniform near zero by the compact smooth kernel and uniform bound on \(\nu_r\) there. Divide by the largest absolute coefficient in the displayed polynomial, which is bounded below by a fixed multiple of \(r^{-j}\) on the chosen sequence. A subsequence of normalized coefficient vectors converges to a nonzero vector; its polynomial vanishes on all \(S\). For the uniform degree bound, the family of positive \(k\)-homogeneous measures with centered \(K\)-ball mass one is compact (write in Euclidean polar coordinates and use equivalence of norms). All derivatives are continuous compact tests. Their nonzero loci cover this compact family by §1, so finitely many derivatives suffice and bound \(j\). Translating back preserves polynomial degree. This asserts containment, not that the support equals an algebraic set. \(\square\)
