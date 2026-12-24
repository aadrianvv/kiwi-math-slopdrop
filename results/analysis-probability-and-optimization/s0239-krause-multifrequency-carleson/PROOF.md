# Multifrequency Carleson: a polynomial obstruction and the sharp common-grid \(L^2\) norm

## 1. Exact question, and what is answered

[Krause, Problem 7, p. 8 of *Some Problems in Harmonic Analysis* (2017)](https://grafakos.missouri.edu/preprints/Problems6.pdf#page=8) asks the growth in the number \(K\) of separated frequencies of the supremal Fourier operator
\[
 C_\Theta f(x)=\sup_{|\lambda|\le c}|T_{\Theta,\lambda} f(x)|,\qquad
 \widehat{T_{\Theta,\lambda} f}(\xi)
 =\widehat f(\xi)\sum_{i=1}^K
 1_{\xi-\theta_i<\lambda}\,\phi(\xi-\theta_i-\lambda)\,\varphi(\xi-\theta_i),
 \tag{1}
\]
where \(|\theta_i-\theta_j|\ge1\), \(c>0\) is the stated small fixed constant (take \(20c<1\)), \(\phi=1\) on \([-c,c]\) and vanishes outside \([-2c,2c]\), and \(\varphi=1\) on \([-5c,5c]\) and vanishes outside \([-10c,10c]\). We take \(e(x)=e^{2\pi i x}\). The posing mentions that individual rational denominators comparable to \(K\) suffice for the motivating application. It proposes a subpolynomial bound \(O_{p,\epsilon}(K^\epsilon)\) as a sufficient route to the full prime range, not as the exact requested exponent.

1. For every fixed \(1<p<\infty\), there are one-separated centers, all with the same prime denominator \(D\asymp_c K\) in lowest terms, for which already \(\|T_{\Theta,0}\|_{p\to p}\gtrsim_p K^{|1/p-1/2|}\). This rules out the suggested uniform subpolynomial bound for every \(p\ne2\), even on that rational subclass. This fixed-cut growth is sharp by the earlier fixed-multiplier theorem cited below. For the *maximal* operator over arbitrary centers and each \(p>2\), this also identifies the polynomial exponent: the worst norm is \(K^{1/2-1/p+o(1)}\) (not an equivalent or a log-factor claim).
2. If all centers lie in a translated grid \(a+D^{-1}\mathbb Z\), \(D\ge1\), then \(\|C_\Theta\|_{2\to2}\lesssim_c\log(2+D)\). The constant does not depend on the number of centers, the size of the numerators, or \(a\). Conversely for every \(K\ge2\) and prime \(D\ge 10(K+1)/c\), the norm is \(\gtrsim\log K\) for some such centers with reduced denominators exactly \(D\). In particular the worst lattice-model order is \(\log K\) at a common prime \(D\asymp_c K\); the lower bound applies also to the unrestricted problem. This does not give the sharp unrestricted \(L^2\) upper bound, nor a logarithmic upper bound with only comparable *individual* denominators and a possibly very large least common denominator.

Prior and relevance. [Cladek–Henriot–Krause–Łaba–Pramanik, arXiv:1604.08695, §3, Propositions 3.1/3.6 and 3.7](https://arxiv.org/pdf/1604.08695) give the general \(O(\log^2 K)\) at \(p=2\) and the crude off-\(2\) estimates recorded in the posing. [Krause, *Some Optimizations for (Maximal) Multipliers*, Theorem 1.5](https://arxiv.org/pdf/1402.1804#page=3) gives the sharp-size upper \(K^{|1/p-1/2|}\) for a single multiplier supported in \(K\) disjoint intervals with uniformly bounded variation on each. The Khintchine/packet mechanism is standard in Fourier-multiplier sharpness (e.g. [Grafakos–Slavíková, illustrative shifted-packet example, p. 37](https://grafakos.missouri.edu/preprints/Paseky3.pdf)); what matters here is exact realization inside (1) with a single common prime denominator and a fixed cutoff. The \(L^2\) lower input is [Karagulyan, *On Weyl multipliers of the rearranged trigonometric system*, Sbornik Math. 211 (2020), Theorem 1.1](https://arxiv.org/pdf/2004.01003#page=4), not a new trigonometric-system lower bound. The recent [Fragkos–Krause–Miheisi–Sun preprint arXiv:2607.05560, Theorems 1.3–1.4](https://arxiv.org/pdf/2607.05560) already gives the full prime-Carleson \(\ell^p\) range using arithmetic structure and is not contradicted by this example. Targeted searches for a lower bound in this exact Problem 7 model or its sharp common-denominator \(L^2\) upper did not find either; no priority is claimed for the individual tools.

## 2. Exact packet embedding

Let \(\sigma\) be any permutation of \(\{1,\ldots,K\}\), and suppose \(D\) is prime and \(D\ge10(K+1)/c\). Set
\[
 \theta_{\sigma(j)}=2\sigma(j)-j/D,\qquad
 \lambda_m=(m+\tfrac12)/D\quad (1\le m\le K).
\]
The centers are one-separated, each denominator is \(D\) in lowest terms, and all the cutoffs \(\lambda_m\) are admissible. Fix a nonzero Schwartz \(G\) with Fourier support in \([-1,1]\). Set \(G_\eta(x)=G(\eta x)\), \(0<\eta<1/(10D)\), and
\[
 f_\eta(x)=G_\eta(x)\sum_{j=1}^K b_j e(2jx).
\]
The packet near \(2\sigma(j)\) has offset \(j/D+O(\eta)\) from its center. At cutoff \(\lambda_m\) this lies below the cutoff exactly when \(j\le m\). Both smooth cutoffs are identically one on all the packet/cutoff combinations in their relevant bands, since all offsets and their differences from cutoffs have magnitude \(<c\); different centers have disjoint band support. Thus
\[
 T_{\Theta,\lambda_m}f_\eta(x)=G_\eta(x)\sum_{j=1}^m b_{\sigma(j)}e(2\sigma(j)x)
 \tag{2}
\]
exactly as functions, not only asymptotically. For every continuous periodic \(H\) and \(1\le p<\infty\), the slowly varying envelope obeys
\[
 \lim_{\eta\downarrow0}\eta\int_\mathbb R|G(\eta x)|^p |H(x)|^p\,dx
 =\|G\|_p^p\int_0^1 |H(x)|^p\,dx. \tag{3}
\]
Indeed change variables \(u=\eta x\), approximate \(|H|^p\) uniformly by trigonometric polynomials, and apply the Riemann–Lebesgue lemma to \(|G|^p\). Formula (3) also applies to a finite maximum of absolute trigonometric sums. Karagulyan's theorem provides \(\sigma,b\) with the \(L^2(\mathbb T)\) max-prefix norm at least \(c\log K\) times \((\sum |b_j|^2)^{1/2}\); one may project its input onto frequencies \(1,\ldots,K\) without increasing the denominator. Replacing \(x\) by \(2x\) preserves normalized torus integrals. Equations (2)–(3) therefore give the \(L^2(\mathbb R)\) lower bound. A prime \(D\) in the required constant-factor range comes from Bertrand's postulate.

At the single cutoff \(\lambda=0\), instead take \(\theta_j=2j+1/D\) for \(j\in A\) and \(2j-1/D\) for \(j\notin A\), for any subset \(A\). Then (2) holds with the partial sum replaced by the exact projection onto \(A\), all other details unchanged. The torus Dirichlet polynomial \(J_K=\sum_{j=1}^K e(2jx)\) has \(L^p\) norm \(\asymp_p K^{1-1/p}\) for \(p>1\), by its sine formula (upper by \(\min(K,C/\|2x\|)\), lower near zero).
- If \(p>2\), Khintchine gives signs with \(W=\sum\varepsilon_j e(2jx)\) having \(\|W\|_p\lesssim_p\sqrt K\). Let \(A_\pm\) be the two sign classes. The difference of those two projections of \(W\) is \(J_K\), so one projection has norm \(\ge\|J_K\|_p/2\).
- If \(1<p<2\), Khintchine gives signs with \(\|W\|_p\gtrsim_p\sqrt K\). Now use input \(J_K\); the difference of its two projections onto \(A_\pm\) is \(W\), so one projection has norm at least \(\|W\|_p/2\).

Equation (3) gives the claimed ratios on the line. The fixed-cut upper follows from the cited multiplier theorem (take variation index 2; the symbols in (1) have uniformly bounded ordinary total variation on each interval). For the claimed maximal polynomial exponent when \(p>2\), interpolate the known \(L^2\) bound \(O(\log^2(2K))\) with the \(L^q\) bound \(O_q(K^{1/2})\) for arbitrary \(q>p\) from Proposition 3.7. One can interpolate finite measurable linearizations of the supremum and then pass to the full supremum by continuity in \(\lambda\) for test functions. The power obtained is \((1/2-1/p)/(1-2/q)\), as close to \(1/2-1/p\) as desired; the lower already holds at one cutoff.

## 3. Grid \(L^2\) upper bound by a periodic fiber

By modulation reduce the translated grid to \(D^{-1}\mathbb Z\). The error from replacing \(\phi\) by \(1\) in (1) is bounded independently of \(K,D\) in the maximal \(L^2\) norm. Indeed \((\phi(t)-1)1_{t<0}\) is smooth, identically zero near zero, and bounded with bounded derivative. Since \(\varphi\) has disjoint translated supports, both the error operator and its \(\lambda\)-derivative have uniformly bounded \(L^2\) multiplier norms. The fundamental theorem of calculus starting at \(-c\), then Minkowski over \([-c,c]\), yields the claimed maximal error norm.

Define \(g_j\) to be the offset-cell piece
\[
 \widehat g_j(\xi)=\widehat f(\xi)\sum_i
  \varphi(\xi-\theta_i)\,1_{[j/D,(j+1)/D)}(\xi-\theta_i).
\]
Only \(O_c(1+D)\) cells are nonzero. They are mutually orthogonal, with \(\sum_j\|g_j\|_2^2\le\|\varphi\|_\infty^2\|f\|_2^2\), since at each \(\xi\) at most one band and one cell can contribute. For \(\lambda=(j+s)/D\), \(0\le s<1\), the cutoff operator with \(\phi=1\) becomes
\[
 \sum_{k<j}g_k+P_s g_j,\qquad \widehat{P_s g}(\xi)=1_{\{D\xi\}<s}\widehat g(\xi), \tag{4}
\]
where braces denote fractional part; this identity uses \(D\theta_i\in\mathbb Z\). Ordered full-cell prefix sums cost \(O(\log(2+D))\) by Rademacher–Menshov: decompose each prefix into at most one aligned dyadic interval per scale, and at each scale bound the pointwise maximum by the square function of its disjoint dyadic block sums, giving \(L^2\) norm at most \(\|f\|_2\).

The periodic cut costs a constant, independent of \(D\). To see this for the compact Fourier support at issue, write \(x=D(n+y)\), \(n\in\mathbb Z,\ 0\le y<1\), and \(\xi=(m+t)/D,\ 0\le t<1\). For
\[
 F_y(t)=D^{-1} e(yt)\sum_m e(my)\widehat g((m+t)/D),
\]
the transforms are
\[
 P_sg(D(n+y))=\int_0^s F_y(t)e(nt)\,dt,\qquad
 \|g\|_2^2=D\int_0^1\|F_y\|_{L^2(0,1)}^2\,dy.
\]
The first identity uses the finite frequency-cell sum and \(e(nm)=1\), the second Parseval in \(n\) and integration in \(y\). For \(F\in L^2(0,1)\) the discrete half-line Carleson estimate is
\[
 \sum_{n\in\mathbb Z}\sup_{0\le s\le1}\left|\int_0^s F(t)e(nt)\,dt\right|^2
 \lesssim\|F\|_{L^2(0,1)}^2. \tag{5}
\]
A direct transfer from the [real partial Fourier integral Carleson theorem, e.g. Oberlin–Seeger–Tao–Thiele–Wright, Theorem 1.2](https://ems.press/journals/jems/articles/4243): each \(H_s(u)=\int_0^s F(t)e(ut)\,dt\) equals its convolution with a fixed Schwartz function \(\kappa\) with \(\widehat\kappa=1\) on \([0,1]\). Cauchy–Schwarz inside the convolution and \(\sup_u\sum_n|\kappa(n-u)|<\infty\) bound the left side by \(C\|\sup_s |H_s|\|_{L^2(\mathbb R)}^2\), which Carleson bounds as desired. Exact profiles and suprema are measurable by continuity in \(s\); no sampling of an arbitrary maximal function is assumed. Consequently \(\|\sup_s|P_s g|\|_2\lesssim\|g\|_2\). Taking the square sum of this bound over \(j\) dominates the maximum over \(j,s\) in (4) by \(C\|f\|_2\). Combined with the full-cell and smooth-error bounds this proves the grid upper.