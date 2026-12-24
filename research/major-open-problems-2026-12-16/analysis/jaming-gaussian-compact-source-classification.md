# Exactly which compactly sourced Gaussian convolutions are extreme

17 December 2026. Research draft, independently proof-checked.

17 December 2026. Companion to the literal Jaming–Matolcsi–Révész Question 3 proof. A new classification for compact sources, not a resolution of Borisov's unrestricted strictly positive question.

Write \(\mathcal C_d\) for the cone of continuous real nonnegative positive definite functions on \(\mathbb R^d\). Let \(g_b(x)=e^{-b|x|^2}\) for \(b>0\), and use \(\widehat h(\xi)=\int h(x)e^{-2\pi i x\cdot\xi}\,dx\).

**Theorems.**
1. For \(0\ne f\in\mathcal C_1\) with compact support and \(b>0\), \(f*g_b\) generates an extreme ray of \(\mathcal C_1\) **if and only if all zeros of the entire function \(\widehat f\) are real**.
2. For any \(d\ge1\), \(a,b>0\), and nonzero compactly supported \(f\in\mathcal C_d\), the strictly positive function \(g_a(f*g_b)\) has strictly positive Fourier transform but never generates an extreme ray of \(\mathcal C_d\).

The first test is independent of \(b\). In particular Jaming–Matolcsi–Révész's compactly supported extreme with nonreal Fourier zeros (their Proposition 3.4) loses extremality after convolution with **every** Gaussian. Conversely, every one-dimensional example in their real-zero Theorem 3.2 stays extreme after such convolution. The original tent-function questions are the corresponding special cases.

## 1. Real zeros imply extremality after smoothing

Fix \(\operatorname{supp} f\subset[-L,L]\), set \(u(z)=\widehat f(z)\), \(F=f*g_b\), and put \(\beta=\pi^2/b\). Thus \(F^\wedge(z)=(\pi/b)^{1/2}e^{-\beta z^2}u(z)\). For a decomposition \(F=G+(F-G)\) in the cone, \(0\le G\le F\) and \(0\le\widehat G\le\widehat F\) on the real axis (integrable positive definite functions have nonnegative transforms). Time-side Gaussian tails give that \(\widehat G\) is entire. Real-axis domination forces each real zero of \(u\) to be a zero of \(\widehat G\) with at least its multiplicity. When these are all the zeros, \(H=\widehat G/\widehat F\) is therefore entire and \(0\le H\le1\) on \(\mathbb R\).

The transform \(u\) is even, of exponential type at most \(2\pi L\), and \(u(0)>0\). Jensen's formula on radius \(2R\) gives an \(O(R)\) count of zeros in radius \(R\ge1\), with multiplicities. Hadamard's factorization thus gives
\[
u(z)=u(0)\prod_j(1-z^2/a_j^2),
\]
where \(a_j>0\) lists the positive real zeros with multiplicity. Indeed the genus-one factors for opposite zeros cancel their exponentials, the paired product converges locally uniformly by the count bound, and the remaining exponential of a linear polynomial is constant by evenness. These statements include finite or empty lists.

For \(|x|\le |y|/2\), \(|y|\ge1\), a product factor has ratio
\[
\frac{|a^2-(x+iy)^2|}{a^2+y^2}
\ge \sqrt{1-\frac{2x^2}{a^2+y^2}},
\]
already with the quantity subtracted at most \(1/2\). Therefore
\[
\log\frac{u(iy)}{|u(x+iy)|}\le C x^2\sum_j\frac1{a_j^2+y^2}\le C' x^2.
\]
The final bound follows by counting \(a_j\le |y|\) and then summing dyadic bands above \(|y|\), even giving \(O(|y|^{-1})\) for the sum. Positivity and \(G\le F\) imply \(|\widehat G(x+iy)|\le\widehat F(iy)\). Cancelling the Gaussian yields
\[
 |H(x+iy)|\le \exp(C'' x^2)\quad (|x|\le |y|/2,\ |y|\ge1).
 \tag{1}
\]

For completeness, \(H\) has global growth at most \(C e^{C|z|^2}\). For every sufficiently large \(r\) choose a radius \(R\in[r+1,r+2]\) at distance at least \(c/r\) from every \(a_j\le2(r+2)\); this is possible by the \(O(r)\) count and a fixed small \(c>0\). On \(|z|=R\), each factor is bounded below by \(|1-R^2/a_j^2|\). The factors with \(a_j<R/2\) are at least one; those with \(R/2\le a_j\le 2R\) are each at least \(c'/r^2\), and number \(O(r)\); and the negative logarithms for \(a_j>2R\) have sum at most \(C R^2\sum_{a_j>2R}a_j^{-2}=O(R)\). Hence \(\min_{|z|=R}|u(z)|\ge e^{-C R\log R}\). The bound \(|\widehat G(z)|\le\widehat F(i\Im z)\), the exponential type of \(u\), and division by the Gaussian now give \(|H(z)|\le e^{C R^2}\) on these circles. Apply maximum modulus to their interiors.

Given \(\epsilon>0\), choose \(\theta<\pi/2\) sufficiently near \(\pi/2\) that \(\cot\theta\le1/2\) and \(C''\cos^2\theta\le\epsilon\sin2\theta\). On the ray of angle \(\theta\), (1) shows that \(H(z)e^{i\epsilon z^2}\) is bounded by 1 where \(\Im z\ge1\); the remaining part has \(|z|\le\sqrt2\) so the bound there may be taken independent of both \(\theta,\epsilon\). The positive real ray also has bound 1. Its global growth order is at most two, strictly below the Phragmén–Lindelöf cutoff \(\pi/\theta\). Thus \(H(z)e^{i\epsilon z^2}\) is bounded by the same constant throughout the sector. For any fixed point of the open quadrant choose each such \(\theta\) above its argument and let \(\epsilon\downarrow0\). This bounds \(H\) on the entire quadrant, including its boundary by continuity. Real-even symmetry reflects the bound to the plane. Liouville and Fourier injectivity give \(G=cF\), as required.

## 2. A complex quartet yields a genuine decomposition

If \(u\) has a nonreal zero \(\zeta\), then \(\Re\zeta\ne0\) since \(u(iy)=\int f(t)e^{2\pi t y}\,dt>0\). Evenness and reality yield four distinct roots \(\zeta,-\zeta,\overline\zeta,-\overline\zeta\). Put
\[
 Q(z)=(z^2-\zeta^2)(z^2-\overline\zeta^{\,2}),
\]
a real even polynomial strictly positive on the real line, with positive minimum there. We remove one factor for each distinct root, irrespective of any additional multiplicity.

If \(w\) is continuous compactly supported in \([-L,L]\) and \(\widehat w(\omega)=0\), define
\[
 {\cal V}_\omega w(t)=-2\pi i\int_t^L e^{2\pi i\omega(t-s)}w(s)\,ds\quad(t\le L),
 \qquad {\cal V}_\omega w(t)=0\quad(t>L).
\]
For \(t<-L\) the integral also vanishes, by the Fourier zero at \(\omega\). Differentiating gives \((D/(2\pi i)-\omega){\cal V}_\omega w=w\), so the Fourier transform divides by \(z-\omega\). This operation preserves the other roots of the quartet until removed. Apply it successively for the four roots to obtain \(h\) supported in \([-L,L]\), with \(\widehat h=u/Q\). It is real and even by Fourier uniqueness. Because each kernel is bounded on \([-2L,0]\), repeated integration and nonnegativity of \(f\) give the bound \(|h(t)|\le C\int_t^L f(s)\,ds\) inside the support. Set \(G=h*g_b\). For \(x\ge L\) the Gaussian \(g_b(x-t)\) is increasing in \(t\in[-L,L]\), so
\[
 |G(x)|\le C\int_{-L}^L f(s)\left(\int_{-L}^s g_b(x-t)\,dt\right)ds
 \le 2LC\,F(x).
\]
Evenness covers \(x\le-L\), and compactness and \(F>0\) bound the ratio also on \([-L,L]\). Furthermore \(0\le\widehat G=\widehat F/Q\le(\inf_{\mathbb R}Q)^{-1}\widehat F\). For sufficiently small \(t>0\), \(F\pm tG\) are therefore nonnegative in both time and Fourier domains, hence positive definite by Fourier inversion. They are not proportional to \(F\), since \(1/Q\) is nonconstant already where \(\widehat F>0\) near zero. Their half-sum is \(F\). This proves necessity.

## 3. Gaussian sandwich: a direct all-dimensional obstruction

Let \(P(x)=g_a(x)(f*g_b)(x)\). Put \(c=ab/(a+b)\), \(\lambda=b/(a+b)\), and let \(L\) bound \(|t|\) on the support of \(f\). Completing the square gives
\[
 P(x)=\int f(t)g_c(t)g_{a+b}(x-\lambda t)\,dt,\quad
 \widehat P(\xi)=\widehat g_{a+b}(\xi)(\widehat f*\widehat g_c)(\lambda\xi).
\]
Here \(\widehat f\ge0\) is integrable, by Bochner (the finite spectral measure has density \(\widehat f\) since \(f\in L^1\)); it is nonzero, and Gaussian convolution is strictly positive. Fix \(0<\eta<c\), replace \(f(t)\) by \(f_0(t)=e^{\eta|t|^2}f(t)\), and call the resulting function \(P_0\). Then \(0\le P_0\le e^{\eta L^2}P\). On the Fourier side the same square completion gives \(\widehat f*\widehat g_{c-\eta}\) in place of the convolution above. Since
\[
\widehat g_u(y)=(\pi/u)^{d/2}e^{-\pi^2|y|^2/u},
\qquad
0<\widehat g_{c-\eta}(y)\le(c/(c-\eta))^{d/2}\widehat g_c(y),
\]
we obtain \(0\le\widehat P_0\le C\widehat P\). Thus \(P_0\) is itself positive definite even though \(f_0\) was not assumed to be, and \(P-tP_0\) is in the cone for sufficiently small positive \(t\). Since Gaussian convolution is injective and \(f_0/f=e^{\eta|t|^2}\) is nonconstant on a neighborhood of zero (where \(f>0\)), this is a nonproportional decomposition. This proves the second theorem.

## 4. Exact comparison

Jaming–Matolcsi–Révész, [J. Fourier Anal. Appl. 15 (2009), arXiv:0801.0941](https://arxiv.org/pdf/0801.0941#page=7), Theorem 3.2, proves the sufficient real-zero criterion for the **unsmoothed compact source**. Their Proposition 3.4 explicitly gives an unsmoothed compactly supported extreme with nonreal Fourier zeros, so their result has no unsmoothed converse. In §6 [Question 3](https://arxiv.org/pdf/0801.0941#page=18) they ask the two Gaussian operations for the specific tent function. The theorem above treats every one-dimensional compact source, distinguishes its Fourier-zero geometries exactly, and covers the second operation for every compact source in any dimension. It does not decide whether some strictly positive non-Gaussian extreme with strictly positive Fourier transform exists outside the sandwich family. Exact title/author and compact-source Gaussian-extremality searches revealed no earlier classification of this form, as opposed to the unsmoothed theorem.
