# Critical Hölder winding-number summation already fails arbitrarily near the constant in degree zero

18 December 2026. Research draft. This is a refinement of Rupert L. Frank and Paata Ivanisvili, [*The Winding Number at the Critical Hölder Exponent 1/3: Failure of Universal Fourier Summation*](https://arxiv.org/html/2607.25862v1), not a new priority claim for Brezis's Question 5.6. Their July 2026 Theorem 1.1 settled that question under its literal multiplier hypotheses; their Remark 1.2(d) leaves open whether one can choose the counterexample of degree zero. The following result gives it with an arbitrarily small periodic real lift, and proves a more general detection property including noncalibrated multipliers.

Let \(\mathbb T=\mathbb R/(2\pi\mathbb Z)\) with normalized Haar measure, \(Q_b(f)=\sum_{k\in\mathbb Z}b(k)|\widehat f(k)|^2\) for \(b\in\ell^\infty(\mathbb Z;\mathbb C)\), and \(\|\phi\|_\alpha=\|\phi\|_\infty+[\phi]_{C^\alpha}\), where \(\alpha=1/3\) and the circle has geodesic distance. 

**Theorem.** If \(b_j\in\ell^\infty(\mathbb Z;\mathbb C)\) and
\[
 Q_{b_j}(e^{i\phi})\longrightarrow 0 \qquad
 \text{for every real }\phi\text{ with }\|\phi\|_{1/3}\le r
 \tag{1}
\]
for some \(r>0\), then \(b_j(k)\to0\) for every fixed \(k\). In fact the even and odd parts satisfy, respectively, the uniform bounds
\[
 \sup_{j,k}\frac{|b_j(k)+b_j(-k)|}{(1+|k|)^{2/3}}<\infty,\qquad
 \sup_{j,k}\frac{|b_j(k)-b_j(-k)|}{1+|k|}<\infty.
 \tag{2}
\]
Only boundedness of the scalar sequences in (1), instead of convergence there, is needed for (2).

Consequently every Brezis summation process \(b_\varepsilon(k)=k\sigma_{k,\varepsilon}\), bounded separately for each \(\varepsilon\) and with \(\sigma_{k,\varepsilon}\to1\) at each fixed \(k\ne0\), fails on some \(f=e^{i\phi}\) with a real periodic lift of arbitrarily small \(C^{0,1/3}\) norm, so \(\deg f=0\). Indeed apply the theorem to any fixed sequence \(\varepsilon_j\downarrow0\) and \(b_{\varepsilon_j}(1)\to1\). This conclusion applies even to complex or oscillating multipliers, without an assumed uniform multiplier bound. Failure means nonconvergence to zero along that sequence; no prescription of a finite incorrect limit is asserted.

## 1. Compact Baire localization gives a smooth phase center

Real and imaginary parts can be studied separately. Complex conjugation of \(e^{i\phi}\) changes \(\phi\) to \(-\phi\) and reflects its Fourier energies; therefore the even and odd parts also separately inherit the stated hypotheses. Consider one real part \(b_j\) satisfying \(b_j(-k)=\epsilon b_j(k)\), where \(\epsilon=1\) in the even case and \(\epsilon=-1\) in the odd case.

Shrink \(r\) to be \(<1/4\). The closed \(\|\cdot\|_\alpha\)-ball \(K\) of radius \(r\) in real phases is compact in the uniform topology by Arzelà–Ascoli and the lower semicontinuity of the Hölder norm for uniform limits. For each fixed \(j\), \(\phi\mapsto Q_{b_j}(e^{i\phi})\) is continuous in that topology since
\[
 |Q_b(f)-Q_b(g)|\le\|b\|_\infty(\|f\|_2+\|g\|_2)\|f-g\|_2 .
\]
Pointwise boundedness covers \(K\) by the relatively closed sets \(E_M=\{\phi\in K:\sup_j |Q_{b_j}(e^{i\phi})|\le M\}\), \(M\ge1\) integral. Thus there is a nonempty relatively uniform-open set inside some \(E_M\). This set contains a smooth phase \(\phi_0\) with \(\|\phi_0\|_\alpha<r\): take any member \(\phi\) of it, replace it by \((1-a)\phi\) for small \(a>0\), and convolve by a smooth nonnegative approximate identity. Convolution preserves the smaller bound and approximates uniformly; the entire operation can be as small as desired in the uniform norm. In particular for a \(\rho>0\) every \(\phi_0+\eta\) with real \(\|\eta\|_\alpha\le\rho\) is in \(E_M\), by the strict norm slack and the relatively open uniform neighborhood. This use of the compact topology, rather than Baire on the big Hölder Banach space itself, is what permits the smooth center.

Put \(g=e^{i\phi_0}\), \(a_m=|\widehat g(m)|^2\), and \(A_m=(a_m+a_{-m})/2\). Let \(s_j=A*b_j\) on \(\mathbb Z\); it has parity \(\epsilon\). If \(h=e^{i\eta}\) for one of the small phases above and \(h_\omega(x)=h(x+\omega)\), the translation-averaging calculation of Frank–Ivanisvili, §4.3 Lemma 4.2 (Parseval in \(\omega\)), gives
\[
 Q_{s_j}(h)=\frac12\int_{\mathbb T}
 \big[Q_{b_j}(gh_\omega)+\epsilon\,Q_{b_j}(g\overline{h_\omega})\big]\,d\omega .
 \tag{3}
\]
Indeed, the two integrated sums have coefficients \(\sum_m a_m b_j(m+n)\) and \(\sum_m a_m b_j(m-n)\) against \(|\widehat h(n)|^2\); parity gives the symmetrized convolution in (3). Absolute interchange follows for each \(j\) from boundedness of \(b_j\) and unit \(L^2\) norms. The integrands are continuous in \(\omega\) in the \(L^2\) sense and their phases stay in \(E_M\), because translation preserves the Hölder norm. Thus
\[
 |Q_{s_j}(h)|\le M ,
 \qquad Q_{s_j}(h)\to0\text{ under (1)}
 \tag{4}
\]
for every such fixed \(h\); in the convergence case use dominated convergence in (3).

The convolution by \(A\) can be inverted without losing any polynomial sequence bound. In fact \(A\) is real, even, nonnegative, and has sum 1. Since \(\operatorname{Re}\widehat g(0)\ge\cos r\), we have \(a_0>1/2\). Its smooth real Fourier series is therefore bounded below by \(2a_0-1>0\) on \(\mathbb T\). Let \(C_m\) be the Fourier coefficients of its smooth reciprocal. They decay faster than any inverse power and \(C*A\) is the delta sequence at zero (all Fourier products absolutely converge). For each \(j\), \(b_j=C*s_j\) by associativity with the original bounded sequence. If \(|s_j(k)|\le B(1+|k|)^u\) uniformly in \(j,k\), then the same type of bound holds for \(b_j\) by \((1+|k-m|)^u\le(1+|k|)^u(1+|m|)^u\) for \(u\ge0\). Under such a bound, \(s_j(k)\to0\) for each \(k\) also implies \(b_j(k)\to0\), by dominated convergence in the convolution.

## 2. Odd detection, using the exact critical barycenter in all frequencies

Use the real Hölder phase \(\psi\) of Frank–Ivanisvili, Lemma 3.3, satisfying the Kahane identity
\[
 \int_{\mathbb T}[\psi(x+t)-\psi(x)]^3\,dx=\sin t .
 \tag{5}
\]
This is the dyadic resonant series from Kahane's 2011 work; their Lemma 3.3 verifies its normalization and the corrected first index. Fix a small scale \(c>0\) with \(2c\|\psi\|_\infty<\pi\). For every integer \(n\ge1\) let \(u_n(x)=c n^{-1/3}\psi(nx)\). Its \(C^\alpha\) seminorm is bounded by \(c[\psi]_\alpha\), since circle distance under multiplication by \(n\) grows by at most \(n\); all its increments are in the single interval \([-2c\|\psi\|_\infty,2c\|\psi\|_\infty]\).

Choose a smooth real odd periodic \(P\) equal to \(v^3\) on this interval. The primary Frank–Ivanisvili Theorem 2.1 gives real \(\Lambda_\ell\) with \(\sum_\ell|\Lambda_\ell|<\infty\) and smooth real periodic phases \(\theta_\ell\) of as small a common \(C^1\)-norm as desired, such that
\[
 P(v)=\sum_\ell \Lambda_\ell B_{e^{i\theta_\ell}}(v),
 \qquad
 B_f(t)=\operatorname{Im}\int_{\mathbb T} f(x+t)\overline{f(x)}\,dx .
\]
Here \(P'(0)=0\) and the signed series is absolutely uniform. Fix the common \(C^1\) bound so small that all
\[
 h_{\ell,\tau,n}(x)=\exp\big(i\theta_\ell(u_n(x)+\tau)\big),\qquad \tau\in\mathbb T,
\]
have phase norm at most \(\rho\), uniformly in \(n,\ell,\tau\); use \(\|\theta_\ell\|_\infty+\|\theta_\ell'\|_\infty c[\psi]_\alpha\). Fubini and the change of variable \(\tau\mapsto\tau+u_n(x)\), exactly as in their Proposition 3.1, now give
\[
 \sum_\ell\Lambda_\ell\int_{\mathbb T} B_{h_{\ell,\tau,n}}(t)\,d\tau
 =\int_{\mathbb T}[u_n(x+t)-u_n(x)]^3\,dx
 =\frac{c^3}{n}\sin(nt).
 \tag{6}
\]
The same \(\Lambda_\ell,\theta_\ell,c\) apply for every \(n\). In the last equality use (5) and invariance of Haar measure under \(x\mapsto nx\). The sine coefficients of \(B_f\) are \( |\widehat f(k)|^2-|\widehat f(-k)|^2\) for \(k\ge1\). Integrating (6) against the sine coefficients and applying the bounded odd \(s_j\), with absolute interchange for each \(j\) from the signed coefficient sum and Parseval, yields
\[
 \frac{c^3}{n}s_j(n)
 = \sum_\ell\Lambda_\ell\int_{\mathbb T}Q_{s_j}(h_{\ell,\tau,n})\,d\tau .
\]
The right side is uniformly bounded by \(M\sum_\ell|\Lambda_\ell|\); under (1) it tends to zero at each \(n\) by (4) and dominated convergence. This proves the required linear bound and pointwise vanishing for the odd \(s_j\).

## 3. Even detection by small cosine probes

Choose a constant \(a>0\) small enough that every phase \(t_n\cos(nx)\), \(t_n=a n^{-1/3}\), has \(\|\cdot\|_\alpha\le\rho\); this follows from \(|\cos(nx)-\cos(ny)|\le\min(2,n\,d(x,y))\). Let \(d_k(t)=|\widehat{e^{it\cos x}}(k)|^2\) for \(k\ge1\). The Fourier energies are symmetric. By multiplying the absolutely convergent exponential series for \(\exp(it e^{ix}/2)\) and \(\exp(it e^{-ix}/2)\),
\[
 \widehat{e^{it\cos x}}(k)
  =\sum_{\ell\ge0}\frac{(it/2)^{2\ell+k}}{\ell!(\ell+k)!},
 \qquad
 |\widehat{e^{it\cos x}}(k)|\le e^{t^2/4}\frac{(t/2)^k}{k!}.
\]
At \(k=1\) the first term is \(it/2\) and the rest is \(O(t^3)\), so \(d_1(t)\asymp t^2\) uniformly for \(0<t\le a\) when \(a\) is small. Also
\[
 \sup_{0<t\le a}\sum_{k\ge2}\frac{d_k(t)}{d_1(t)} k^{2/3}=O(a^2)<1/2
\]
on further decreasing \(a\).

Let \(v_j(n)=s_j(n)-s_j(0)\), \(n\ge1\). Since the Fourier energies sum to one,
\[
 D_j(n):=\frac{Q_{s_j}(e^{it_n\cos(nx)})-Q_{s_j}(1)}{2d_1(t_n)}
   =v_j(n)+\sum_{k\ge2}\frac{d_k(t_n)}{d_1(t_n)}v_j(kn).
 \tag{7}
\]
The sum at the right defines a fixed operator \(T\) of norm \(<1/2\) on the sequence space with norm \(\sup_{n\ge1}|v(n)|/n^{2/3}\). Each \(v_j\) belongs to that space because each \(s_j\) is bounded, and (4) gives \(\sup_j\|D_j\|<\infty\). Thus \((I+T)^{-1}=\sum_{p\ge0}(-T)^p\) gives a uniform bound on \(v_j\). Under (1), \(D_j(n)\to0\) pointwise by (4). Any uniformly bounded sequence in this weighted norm that tends to zero pointwise has the same property after applying \(T\), by the absolutely summable weighted row bounds. By iteration and the uniform geometric tail of the Neumann series, \(v_j\to0\) pointwise. Finally \(s_j(0)=Q_{s_j}(1)\) is uniformly bounded and tends to zero under (1). Evenness gives the same conclusions for all integer \(n\). Section 1 transfers both parity estimates to \(b_j\), completing the proof.

The original primary question is [Brezis, *Some of my favorite open problems*, 2023, Open Problem 5.6, printed p.324](https://ems.press/content/serial-article-files/40170#page=18). The exact endpoint nonexistence (without degree-zero restriction) and the two autocorrelation identities used here are credited above. In contrast, no pair with identical Fourier moduli but different winding numbers at the critical regularity is constructed here (Brezis Question 5.5).