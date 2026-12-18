# Scalar cube tests for Maz’ya’s directional Sobolev multiplier (Problem 60)

Research manuscript. Independently checked internally; not externally refereed.

[Problem 60, §7.6, p. 31 of the 2018 paper](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=31) asks for a necessary and sufficient condition on a measurable coefficient \(a\) for \(\|a\,\partial_n u\|_2\le C\|u\|_{W^{2,2}}\), in dimension \(n>3\). We give a uniform local cube-test criterion only involving \(|a|^2\) and an explicit smooth kernel. It applies with no transverse independence or doubling assumption. The general nonhomogeneous \(T1\) theorem is an essential imported result, not reproved here.

**The criterion.** Set \(\mu=|a|^2\,dx\) and use the equivalent Sobolev norm \(\|(1-\Delta)u\|_2\). For \(j\in\mathbb Z^n\) put \(D_j=j+[0,1)^n\), \(C_j=j+[-2,3]^n\), \(\mu_j=\mu|_{C_j}\). For \(0<\eta\le1\), define
\[
 K_\eta(z)=\int_{2\eta}^{\infty}(t-2\eta)e^{-t}(4\pi t)^{-n/2}e^{-|z|^2/(4t)}
 \left(\frac1{2t}-\frac{z_n^2}{4t^2}\right)dt .
 \tag{1}
\]
Then the inequality holds for all \(u\in C_c^\infty\) if and only if \(a\in L^2_{\rm loc}\) and
\[
 B=\sup_{\substack{j,\ 0<\eta\le1\\Q\text{ axis-parallel cube},\ \mu_j(Q)>0}}
 \frac1{\mu_j(Q)}\int_Q\left|\int_Q K_\eta(x-y)\,d\mu_j(y)\right|^2\,d\mu_j(x)<\infty .
 \tag{2}
\]
The best constant in the indicated norm is comparable to \(B^{1/4}\) with dimensional constants; the supremum for zero measure is zero. In (2), it suffices to use \(\eta=2^{-k}\), \(k\ge0\). The same criterion, interpreted as \(\|\partial_n u\|_{L^2(\mu)}\le C\|(1-\Delta)u\|_2\), works for a positive locally finite Radon measure \(\mu\).

### 1. Kernel estimates and automatic growth

Write \(m=n-2\) and \(A=1-\Delta\). For the Fourier convention \(\widehat\nu(\xi)=\int e^{-ix\cdot\xi}\,d\nu(x)\), the convolution kernel (1) has multiplier
\[
 \widehat K_\eta(\xi)=
 \frac{\xi_n^2}{(1+|\xi|^2)^2}\,e^{-2\eta(1+|\xi|^2)}.
 \tag{3}
\]
Indeed (1) integrates the negative second derivative of the Euclidean heat kernel, and \(\int_{2\eta}^{\infty}(t-2\eta)e^{-ta}\,dt=e^{-2\eta a}/a^2\). The kernels are real, even, and smooth. For \(l=0,1\) and \(z\ne0\),
\[
 |\nabla^l K_\eta(z)|\le C_n\int_0^\infty t^{-(n+l)/2}e^{-t-|z|^2/(8t)}dt
 \le C_n|z|^{-(m+l)}.
 \tag{4}
\]
The first bound uses the Gaussian derivative estimate and \(t-2\eta\le t\); for the second drop \(e^{-t}\) and substitute \(|z|^2/(8t)\). For \(|z|\ge1\) the same estimate is \(C_ne^{-c_n|z|}\): extract \(e^{-c_n|z|}\) from half of \(e^{-t-|z|^2/(8t)}\). Thus (4) gives uniform standard \(m\)-dimensional Calderón–Zygmund size and first-difference estimates for \(K_\eta(x-y)\) in both variables; the gradient estimate applies along any segment of length at most half the separation.

For \(0<\eta\le1\) and \(|z|\le\sqrt\eta\) the integrand in (1) is nonnegative; on \(3\eta\le t\le4\eta\) its integral is at least \(c_n\eta^{-m/2}\). In fact the factor in parentheses is at least \(c/t\) for all \(t\ge2\eta\), and the other factors on the restricted interval are bounded below by the corresponding dimensional multiples of \(\eta\), \(1\) and \(\eta^{-n/2}\). For a cube \(Q\) of diameter at most \(1/\sqrt2\), choose dyadic \(\eta\) between \(\operatorname{diam}(Q)^2\) and twice that value. The inner integral in (2) is at least \(c_n\operatorname{diam}(Q)^{-m}\mu_j(Q)\) throughout \(Q\). Hence (2) implies \(\mu_j(Q)\le C_n\sqrt B\,\ell(Q)^m\). Every sufficiently small ball lies in such a cube within some \(C_j\): take the unit cell containing its center and the centered side-\(2r\) cube. Cover larger balls of radius at most one by finitely many fixed small balls. Consequently
\[
 \mu(B(x,r))\le C_n\sqrt B\,r^m\quad(0<r\le1),
 \qquad
 \mu_j(B(x,r))\le C_n\sqrt B\,r^m\quad(0<r<\infty).
 \tag{5}
\]
For the second inequality at \(r>1\), each fixed-size \(C_j\) is covered by a bounded number of unit balls. In particular \(B=0\) forces \(\mu=0\). The local growth also follows directly from the Sobolev inequality by using \((x_n-y_n)\chi((x-y)/r)\), with \(\chi=1\) on the unit ball, whose squared second-order Sobolev norm is \(O(r^{n-2})\) and directional derivative is one on \(B(y,r)\). This provides local finiteness for the original coefficient.

### 2. Identification of the positive Gram operators and necessity

For any compactly supported bounded \(g\), put \(\nu=g\,\mu\), a finite measure, and let \(w=-\partial_n A^{-1}\nu\) as a tempered distribution. The equality
\(\langle w,Au\rangle=\langle g,\partial_n u\rangle_{L^2(\mu)}\) holds (using the corresponding conjugation convention). If the Sobolev inequality holds with constant \(C\), the span \(A C_c^\infty\) is dense in \(L^2(dx)\), since any orthogonal vector solves \(A f=0\) distributionally and is zero by Fourier transform. Riesz representation gives an \(L^2\) representative of the functional of norm at most \(C\|g\|_{L^2(\mu)}\). It equals \(w\) as a distribution, since their difference solves \(A v=0\) in tempered distributions. The same conclusion holds on every \(\mu_j\) by restriction.

For a compactly supported measure \(\nu\) the Gaussian multiplier (3) is integrable, so Fourier inversion and Fubini give the exact identity
\[
 \iint K_\eta(x-y)\,d\nu(y)\,d\bar\nu(x)
 =\frac1{(2\pi)^n}\int_{\mathbb R^n}
     e^{-2\eta(1+|\xi|^2)}
     \frac{\xi_n^2}{(1+|\xi|^2)^2}|\widehat\nu(\xi)|^2\,d\xi
 =\|e^{-\eta A}w\|_2^2.
 \tag{6}
\]
In particular the \(L^2(\mu_j)\) integral operator \(G_{\eta,j}\) with kernel \(K_\eta\) is positive and self-adjoint (positivity as a quadratic form, not necessarily as a pointwise kernel). Each is bounded a priori at fixed \(\eta,j\) by boundedness of the smooth kernel and finiteness of \(\mu_j\). Heat contraction and (6) yield \(\|G_{\eta,j}\|\le C^2\). Testing \(1_Q\) and restricting the output to \(Q\) gives \(B\le C^4\).

### 3. Sufficiency: nonhomogeneous \(T1\) on each fixed block

Use [Nazarov–Treil–Volberg, Acta Math. 190 (2003), Theorem 9.1, p. 206](https://projecteuclid.org/journals/acta-mathematica/volume-190/issue-2/The-Tb-theorem-on-non-homogeneous-spaces/10.1007/BF02392690.pdf#page=56), in its a priori bounded case, with both accretive functions equal to one. The input is a measure of uniform global \(m\)-growth, a standard \(m\)-Calderón–Zygmund kernel, \(T1,T^*1\) in \(\mathrm{BMO}^2_\lambda\) for some fixed \(\lambda>1\), and the bound (9.1) on cube pairs. The proof in §9.4 is quantitative in the growth, kernel, BMO and cube-pair constants. We check these actual hypotheses rather than using an antisymmetric-kernel corollary. Growth and kernel bounds are (5) and (4).

Put \(\sigma=\mu_j\), \(T=G_{\eta,j}\), a fixed smooth-kernel operator, and \(x_Q\) the center of \(Q\). For \(x\in Q\), split \(T1(x)\) at \(3Q\). By (2),
\(\|1_Q T1_{3Q}\|_{L^2(\sigma)}\le\sqrt B\,\sqrt{\sigma(3Q)}\).
Subtract the constant \(T1_{\mathbb R^n\setminus3Q}(x_Q)\) from the other term: the difference is bounded by
\[
 C_n\sqrt B\sum_{k\ge0}2^{-k}\le C_n'\sqrt B.
\]
Indeed on each outer concentric shell at distance comparable to \(2^k\ell(Q)\), the segment from \(x_Q\) to \(x\) stays a comparable distance from the shell in sup norm, hence also in Euclidean norm up to dimensional constants; (4) then gives \(C_n\ell(Q)(2^k\ell(Q))^{-m-1}\), and (5) bounds the shell mass. The \(L^2(\sigma|_Q)\) oscillation about this constant is thus at most \(C_n\sqrt B\,\sqrt{\sigma(3Q)}\), and the true mean minimizes it. This is \(\mathrm{BMO}^2_3(\sigma)\). The adjoint is the same operator. Positivity gives (9.1) even for all cube pairs \(Q,R\): by (6) and Cauchy–Schwarz for the positive form,
\[
 |\langle T1_Q,1_R\rangle|^2
 \le \langle T1_Q,1_Q\rangle\,\langle T1_R,1_R\rangle
 \le B\,\sigma(Q)\sigma(R),
\]
where the last step uses the local tests and ordinary Cauchy–Schwarz. Thus the theorem yields \(\|G_{\eta,j}\|\le C_n\sqrt B\), uniformly. One can see the quantitative scaling by first applying it to \(\mu/\sqrt B\), for which the test constant is one and all bounds are dimensional, then scaling the integral operator back. The case \(B=0\) was disposed of in §1. This application of \(T1\) also explains why a single, scalar, same-cube test suffices despite the signed kernel.

For the global operator \(G_\eta\) on \(\mu\), take bounded compactly supported \(f\). On \(D_j\), the part with \(y\in C_j\) has the preceding block bound. Sum its squared norm over \(j\), using disjoint \(D_j\) and uniformly bounded overlap of \(C_j\). The rest has \(|x-y|\ge2\) and its absolute kernel is bounded by \(C_ne^{-c_n|x-y|}\). By covering annuli by unit balls and using (5), its row and column integrals are bounded by \(C_n\sqrt B\); the Schur test handles this part. It follows that \(\|G_\eta\|\le C_n\sqrt B\) globally.

Finally take \(\nu=g\,\mu\) in (6). The left side is at most \(C_n\sqrt B\|g\|_{L^2(\mu)}^2\). Let \(\eta\downarrow0\) along dyadic times. Monotone convergence of the nonnegative Fourier integrand shows \(w=-\partial_n A^{-1}(g\,\mu)\in L^2(dx)\) with norm \(\le C_n B^{1/4}\|g\|_{L^2(\mu)}\). Pair \(w\) with \(Au\) and take the supremum over compactly supported bounded \(g\), which are dense in \(L^2(\mu)\). This is the asserted Sobolev inequality.

### 4. The growth condition alone is not sufficient

For comparison, let \(x=(z,w)\in\mathbb R^{n-2}\times\mathbb R^2\) with \(x_n=w_2\), and fix \(1/2<\beta<1\). Use density
\[
 |a(x)|^2= \frac{\mathbf 1_{0<|w|<e^{-2}}}{|w|^2\log^{2\beta}(1/|w|)}.
\]
The normal density integrates finitely, so projecting a ball to the \(z\)-plane gives the uniform growth \(\mu(B(x,r))\lesssim r^{n-2}\). Choose a smooth \(h\) on the real line equal to zero on \((-\infty,0]\), one on \([1,\infty)\), and between zero and one. For \(L>2\), put \(\phi_L(r)=h(\log(1/r)/L)\), extended by one at zero. Choose \(\psi\in C_c^\infty(\mathbb R^{n-2})\) equal to one on a ball and take \(u_L(z,w)=\psi(z)w_2\phi_L(|w|)\). On the annulus \(e^{-L}\le r\le1\), \(|\phi_L'|\lesssim (Lr)^{-1}\) and \(|\phi_L''|\lesssim (Lr^2)^{-1}\); the squared normal Hessian integral of \(w_2\phi_L\) is \(O(L^{-1})\). The zeroth and first squared integrals are \(O(L^{-2})\), using \(h(s)\lesssim s\) for \(s\ge0\) and \(\int_0^1 r\log^2(1/r)\,dr<\infty\). Thus \(\|Au_L\|_2^2=O(L^{-1})\), whereas the squared weighted directional norm is \(\gtrsim L^{1-2\beta}\) from the core \(r<e^{-L}\) where the derivative is one on the chosen \(z\)-ball. The squared quotient diverges.

### Scope and prior

[Maz’ya–Shaposhnikova, Theory of Sobolev Multipliers (2009), §10.1.2, Example 10.1.1 and (10.1.11), pp. 378–379](https://ndl.ethernet.edu.et/bitstream/123456789/25592/1/Vladimir%20G.%20Mazya.pdf#page=386) gives the exact Morrey criterion when \(a=a(x')\) is independent of the differentiated variable. That original criterion has \(|a(x')|^2\) under the integral, though the display after Problem 60 in the 2018 list appears to print \(a(x')\) alone. The book also shows why the general problem cannot be replaced with the usual isotropic \(W^{1,2}\) multiplier requirement. Our criterion uses the classical nonhomogeneous theorem just cited; the local cube formulation also appears in [Volberg’s 2015 paper, Theorem 1.1](https://www.mathnet.ru/links/e8962b33f454783e317dcd434f0b6549/aa1436.pdf#page=4), and a different cube-grid formulation in [Villarroya, Theorem 4.1](https://arxiv.org/pdf/2104.01277#page=7). A focused search of the exact problem and directional Sobolev-weight criteria did not locate an earlier reduction of arbitrary coefficients to the explicit heat cube tests above. This is not a claim of exhaustive priority, a capacitary characterization, or an extension to \(p\ne2\).
