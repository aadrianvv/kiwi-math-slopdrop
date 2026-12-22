# Sharp dimension growth for the logarithmic Riesz-projection norm

Research draft, December 18, 2026.

Equip \(\mathbb T^d\) with probability Haar measure. Let \(P_d\) be the Riesz projection retaining precisely frequencies in \(\mathbb Z_{\ge 0}^d\). For \(p>0\) use the usual boundary \(L^p\) size; set \(\|h\|_0=\exp(\int\log|h|)\), allowing zero if the logarithmic integral is \(-\infty\). Write
\[
C_d(q,p)=\sup_{F\ne 0}\frac{\|P_d F\|_p}{\|F\|_q}.
\]
In the lower bound it is enough to take trigonometric polynomials. No triangle inequality for the \(p=0\) size is asserted.

**Theorem.** For each \(1<q<2\), uniformly over \(0\le p\le q\) in the sense of squeezing by the same two endpoint bounds,
\[
\lim_{d\to\infty} C_d(q,p)^{1/d}=\csc(\pi/q).
\]
Consequently, if \(\mathfrak q(d)\) is the minimal \(q\) for which \(\|P_dF\|_0\le\|F\|_q\) for every \(F\), then \(\mathfrak q(d)\to2\). In fact for every fixed \(1<q<2\), already for all sufficiently large \(d\) there is a trigonometric polynomial violating contractivity at \(p=0\), so \(\mathfrak p_d(q)=-1\) in the Brevig–Llinares–Seip convention. This establishes the dimension-limit assertion of their weak critical exponent conjecture. It does not establish continuity and strict increase in \(q\), the exact finite-\(d\) value \(\mathfrak q(d)=2d/(d+1)\), or the full critical-exponent formula.

## 1. A random-translate amplification inequality

Let \(1\le q\le2\), let \(F\) be a trigonometric polynomial on \(\mathbb T^d\) with \(\|F\|_q=1\), and set \(H=P_d F\). For any \(u>0\), put \(r=\Pr\{|H(Z)|\ge u\}\) where \(Z\) is uniform. For any integer \(m\ge1\) the following estimate holds:
\[
\log C_d(q,0)\ \ge\
\big[1-(1-r)^m\big]\log^+\!\left(\frac{u}{m^{1/q}}\right)-\frac{\log2}{q}.
\tag{1}
\]
All the translates in the proof are on the **same** torus; there is no dimension cost in taking very large \(m\).

Indeed, for independent uniform \(Y_1,\dots,Y_m\in\mathbb T^d\) and independent uniform scalar phases \(\xi_0,\dots,\xi_m\), independent also of the translations, put \(a=m^{1/q}\) and
\[
G(z)=a\xi_0+\sum_{i=1}^m\xi_i F(zY_i).
\]
The phases and translations will eventually be fixed, not included as coordinates of \(z\). Conditional on all translations, orthogonality of the phases, concavity of \(x^{q/2}\), and its subadditivity for \(q/2\le1\) show
\[
\mathbb E_\xi |G(z)|^q
\le\bigl(a^2+\sum_i|F(zY_i)|^2\bigr)^{q/2}
\le a^q+\sum_i|F(zY_i)|^q.
\]
Integration and concavity of the logarithm give \(\mathbb E\log\|G\|_q\le q^{-1}\log(2m)\).

Translation commutes with \(P_d\), and \(P_d1=1\). At fixed \(z,Y\), apply the one-variable Jensen identity to any one phase, conditioning on the others:
\[
\int_{\mathbb T}\log|b+c\xi|\,d\xi=\log\max\{|b|,|c|\}.
\]
Choosing the phase with maximal coefficient proves
\[
\mathbb E_\xi \log|P_dG(z)|\ge \log\max\{a,|H(zY_1)|,\ldots,|H(zY_m)|\}.
\]
All exchanges of logarithmic integrals are justified directly: the positive log is bounded for each \(F,m\), and integration in the independent phase \(\xi_0\), whose coefficient \(a\ge1\) never vanishes, bounds the expected negative log uniformly in the remaining complex displacement. In fact a translated circle of radius \(a\ge1\) meets a disk of radius \(0<\varepsilon<1/2\) in a normalized arc of size \(O(\varepsilon/a)\), and integration of this bound over \(\varepsilon=e^{-t}\) gives the negative-log bound. The same bound applied to the constant Fourier coefficient of \(G\), and \(|\widehat G(0)|\le\|G\|_q\), handles the denominator. For each deterministic \(z\), the \(zY_i\) are i.i.d. Haar, so the expected log numerator is at least \(\log a+[1-(1-r)^m]\log^+(u/a)\). Subtract the expected log denominator and bound the resulting average log ratio by its supremum. This proves (1), without selecting distinct favorable draws for numerator and denominator.

## 2. The exact exponential rate

Choose a one-variable trigonometric polynomial \(f\) with \(\|f\|_q=1\), putting \(h=P_1f\) and \(A=\int|h|^q>1\). The Haar law tilted by \(|h|^q/A\) gives \(\log|h|\) finite absolute mean \(t\): boundedness of \(h\) and boundedness of \(x^q|\log x|\) at zero suffice. For its relative entropy \(D=qt-\log A\ge0\), put \(F(z)=\prod_{j=1}^d f(z_j)\) and \(H(z)=\prod_{j=1}^d h(z_j)\). For each fixed \(\eta>0\), the tilted product law gives probability at least \(1/2\) for the event
\[
d(t-\eta)\le\log|H(Z)|\le d(t+\eta)
\]
when \(d\) is large. The change of measure on that event gives
\[
r_d=\Pr\{|H(Z)|\ge e^{d(t-\eta)}\}\ge \tfrac12 e^{-d(D+q\eta)}.
\]
Use \(u=e^{d(t-\eta)}\) and \(m=\lceil e^{d(D+(q+1)\eta)}\rceil\) in (1). Then \(m r_d\to\infty\) and
\[
\frac1d\log\frac{u}{m^{1/q}}
=\frac{\log A}{q}-(2+1/q)\eta+o(1).
\]
First let \(d\to\infty\), then \(\eta\to0\). This proves \(\liminf_d C_d(q,0)^{1/d}\ge\|P_1f\|_q\).

By Hollenbeck–Verbitsky the sharp one-variable \(L^q\to L^q\) norm equals \(\csc(\pi/q)>1\). Trigonometric polynomial approximation in \(L^q\), and boundedness of \(P_1\), allow \(\|P_1 f\|_q\) to approach that value. Conversely \(\|h\|_0\le\|h\|_p\le\|h\|_q\) on probability Haar. Applying the one-variable \(L^q\) bound one coordinate at a time gives \(C_d(q,q)\le\csc(\pi/q)^d\) (equality also follows by tensoring sharp approximations). This proves the theorem.

For the corollary, \(C_d(2,0)\le1\) by orthogonal projection and Jensen. For a fixed \(q<2\) with \(q>1\), the strict lower bound \(C_d(q,0)>1\) for all large \(d\) rules out every smaller source exponent by monotonicity of source \(L^q\) sizes. This gives \(\liminf\mathfrak q(d)\ge2\), hence the claimed limit. No identification of the exact threshold at any given \(d\) is needed.

## 3. Provenance and exact scope

- Ole Fredrik Brevig, Adrián Llinares, Kristian Seip, [*Critical Exponents of the Riesz Projection*, §4, weak conjecture and Theorem 12](https://arxiv.org/html/2402.09787#S4), first posted February 2024, [online 26 October 2024](https://doi.org/10.1007/s40315-024-00566-z), CMFT 26 (2026), 123–140. The weak conjecture includes exactly \(\mathfrak q(d)\to2\). Their Theorem 12 proves \(\lim_d\mathfrak p_d(q)\le0\) for each fixed \(q<2\), using spherical Fourier sums and positive \(p\); it permits \(\mathfrak p_d(q)\downarrow0\) without ever being \(-1\). They ask for spherical-kernel Mahler estimates as a possible way to obtain eventual \(-1\). The argument above proves eventual \(-1\) and the exact exponential norm growth without a spherical-kernel Mahler estimate.
- Brian Hollenbeck and Igor E. Verbitsky, [*Best Constants for the Riesz Projection*](https://doi.org/10.1006/jfan.2000.3616), J. Funct. Anal. 175 (2000), 370–392, supplies the one-dimensional \(L^q\) sharp constant; the dimension-growth **upper** is already immediate from their constant.
- Sergei Konyagin, Hervé Queffélec, Eero Saksman, Kristian Seip, [*Riesz projection and bounded mean oscillation for Dirichlet series*, Theorem 2.1 and proof](https://arxiv.org/pdf/2005.11951#page=3), Studia Math. 262 (2022), 121–149. Their asymptotic \(L^\infty\)-source critical exponent \(2\) is dual to losing \(L^q\to L^1\) contractivity for \(q<2\). The geometric-mean \(p=0\) assertion here is not the \(L^1\) dual assertion.
- Xiangdi Fu and Dilong Li, [*On the contractivity of the Riesz projection*](https://arxiv.org/abs/2609.08603), September 2026, claims the remaining range of the original **one-dimensional** conjecture of Brevig–Ortega-Cerdà–Seip–Zhao. Neither their claimed one-dimensional lower contractivity bounds nor the tensorized lower contractivity bounds give the dimension-limit noncontractivity or the norm-growth equivalent proved here. Nothing in the proof uses their claim.
- Targeted searches by the weak-conjecture wording, logarithmic/geometric-mean norm, polytorus growth, and the corresponding MathDB/AI preprint identifiers found no earlier result at \(p=0\). This is the high-dimensional limit statement, not a new answer to the one-dimensional problem.
