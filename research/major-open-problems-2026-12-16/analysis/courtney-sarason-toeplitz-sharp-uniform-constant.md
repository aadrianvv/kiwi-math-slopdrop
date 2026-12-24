# The sharp Courtney–Sarason constant for finite self-adjoint Toeplitz induction

Research draft, 17 December 2026. Independently checked in draft; external novelty review pending.

Courtney–Sarason, [*A mini-max problem for self-adjoint Toeplitz matrices*](https://journals.msp.org/mscand/article/view/499), Math. Scand. 110 (2012), 82–98, minimize the \(L^\infty\) norm \(c_A\) of a symbol inducing a prescribed finite self-adjoint Toeplitz matrix \(A\), then set \(c_N=\max_{A\ne0}c_A/\|A\|\) in size \(N+1\). Section 8 asks whether \(c_N>\pi/2\) for every \(N>1\) (Question 1) and what \(\sup_Nc_N\) is (Question 3). This note settles both, and identifies the limit. The printed article gives \(c_N\le2\sqrt2\), crediting an adaptation by Timotin; its earlier [arXiv version](https://arxiv.org/abs/1009.2553) records \(2\), which the subsequent printed version does not claim. The sharp constant below is larger than \(2\).

**Theorem.** Let \(\beta\in(0,\pi/2)\) be the unique solution of \(\beta=\cos\beta\). In the normalization of Courtney–Sarason,
\[
 \frac{\pi}{2}<c_N<\frac{\pi}{2\beta}\quad(N>1),\qquad
 \sup_{N\ge1}c_N=\lim_{N\to\infty}c_N=\frac{\pi}{2\beta}
       =2.12532529\ldots.
\]
The only finite-size exact value used here is the known \(c_1=\pi/2\). No assertion is made about strict monotonicity (Question 2) or the form or uniqueness of finite-dimensional optimizing symbols (Question 4).

Write \(dm(t)=dt/(2\pi)\), \(\widehat f(k)=\int f(t)e^{-ikt}\,dm(t)\), \(n=N+1\), and \(A=(a_{j-k})_{0\le j,k<n}\). A symbol is an \(f\in L^\infty(\mathbb T)\) with \(\widehat f(k)=a_k\) for \(|k|\le N\); it may be taken real, by replacing any complex symbol by its real part.

## 1. Uniform optimal upper bound

Normalize \(\|A\|=1\). The two positive semidefinite Toeplitz matrices \(I\pm A\) admit positive representing measures \(\mu_\pm\) on the circle up to Fourier degree \(N\). To see this directly for any positive Toeplitz matrix, represent its entries as the Gram matrix of \(v_0,\ldots,v_{n-1}\). The Gram identities make \(v_j\mapsto v_{j+1}\) a well-defined isometry between the spans at \(j=0,\ldots,n-2\) and \(j=1,\ldots,n-1\). Extend it to a unitary on the finite-dimensional span of all vectors and take the spectral measure of \(v_0\), with the Fourier sign corresponding to the Gram convention. Its moments are the Toeplitz entries. Put
\[
 \nu=(\mu_++\mu_-)/2,\qquad \sigma=(\mu_+-\mu_-)/2.
\]
Then \(\nu\) is a probability measure with \(\widehat\nu(k)=0\) for \(1\le |k|\le N\), \(|\sigma|\le\nu\), and \(\widehat\sigma(k)=a_k\) for \(|k|\le N\).

Let \(C=\pi/(2\beta)\), \(\alpha=\pi/2+\beta\), and let \(\Psi\) be the even step function equal to \(C\) for \(|t|<\alpha\) and to \(-C\) on the complementary arc (the values at jumps do not matter). Its zeroth and first coefficients are
\[
 \widehat\Psi(0)=C(2\alpha/\pi-1)=1,\qquad
 \widehat\Psi(1)=\widehat\Psi(-1)=\frac{2 C}{\pi}\sin\alpha=1.
\]
Here \(\sin\alpha=\cos\beta=\beta\). Define the Fejér kernel \(F_N(t)=n^{-1}|\sum_{j=0}^{n-1}e^{ijt}|^2\) and the real reproducing kernel
\[
 K_n(t)=F_N(t)\Psi(nt).
\]
It satisfies \(|K_n|\le C F_N\). Moreover, \(\widehat K_n(k)=1\) for \(|k|\le N\): for \(k=0\) this uses only the constant coefficient; for \(1\le k<n\) the two contributions are \(1-k/n\) from \(\widehat\Psi(0)\) and \(k/n\) from \(\widehat\Psi(1)\); negative indices follow by symmetry. Thus \(f=K_n*\sigma\) is a symbol for \(A\), and
\[
 |f|\le C\, F_N*\nu=C
\]
since \(F_N\) is a trigonometric polynomial of degree at most \(N\) and \(\widehat\nu(k)=0\) for \(1\le|k|\le N\). All convolution pairings are between a bounded Borel kernel and a finite measure; choices at the finitely many kernel jumps affect at most a null set in the resultant symbol.

In fact \(c_N<C\) for each finite \(N\). For fixed \(A\), elementary real Hahn–Banach identifies \(c_A\) with the norm on real trigonometric polynomials of degree at most \(N\), with their \(L^1(m)\) norm, of \(p\mapsto\int p\,d\sigma\): its \(L^1\) extensions are precisely integration against real inducing symbols. The maximum is realized by a nonzero polynomial \(p\), which has zero set of measure zero. If \(c_A=C\) for a norm-one \(A\), the constructed \(f\) must attain equality in \(|\int fp\,dm|\le C\|p\|_1\), so \(|f|=C\) a.e.

To rule this out, equality a.e. in \(C F_N*|\sigma|\le C F_N*\nu=C\) first forces \(|\sigma|=\nu\) by integrating, so \(\sigma=\varepsilon\,\nu\) for a sign \(\varepsilon(y)\in\{-1,1\}\). Equality in the real triangle inequality for the convolution then says that for a.e. \(t\), the value \(\Psi(n(t-y))\varepsilon(y)\) is constant as a function of \(y\), for \(\nu\)-a.e. \(y\). Indeed, for each \(y\) the translated \(F_N(t-y)\) is strictly positive except at finitely many \(t\), so these zero weights do not affect the assertion by Fubini. It follows by Fubini again that for \(\nu\times\nu\)-a.e. \(y,y'\),
\[
 \Psi(n(t-y))\varepsilon(y)=\Psi(n(t-y'))\varepsilon(y')
        \quad\text{for }m\text{-a.e. }t.
\]
Integrating in \(t\) and using \(\widehat\Psi(0)=1\) forces equal signs, and hence \(\sigma=\nu\) or \(-\nu\). This gives \(A=I\) or \(-I\), both with \(c_A=1<C\), a contradiction. Finally \(c_A\) is continuous in the finite-dimensional coefficient vector: the norm of the difference is bounded above by the sup norm of its truncated Fourier polynomial (an inducing symbol). Compactness of the norm-one matrices now gives \(c_N<C\).

## 2. Sharpness in the limit, even with circulant witnesses

For any real trigonometric polynomial \(p\) of degree at most \(n-1\), let \(t_j=2\pi j/n\) and \(\sigma_p=n^{-1}\sum_{j=0}^{n-1}\varepsilon_j\delta_{t_j}\), where \(\varepsilon_j=\operatorname{sgn}(p(t_j))\) and either sign is chosen at a zero. Its finite Toeplitz matrix \(A_p\) has norm one: it is diagonal with eigenvalues \(\varepsilon_j\) in the orthonormal discrete Fourier basis \(n^{-1/2}(e^{-i k t_j})_{k=0}^{n-1}\). For any symbol \(f\) of \(A_p\), the moment conditions give \(\int f p\,dm=\int p\,d\sigma_p\). Consequently
\[
 c_{n-1}\ \ge\ \frac{\frac1n\sum_j |p(t_j)|}{\int |p|\,dm}. \tag{1}
\]

Put \(r=\sin\beta\). Take any fixed nonzero trigonometric polynomial \(u=v+iw\) with only strictly negative frequencies and with \(\|v\|_1>0\). For every \(n\) larger than its degree, apply (1) to
\[
 p_n(t)=r v(t)+\operatorname{Re}\!\big(e^{int}u(t)\big)
          =(r+\cos nt)v(t)-\sin(nt)w(t).
\]
Its first term has degree \(<n\), and all nonzero positive frequencies in \(e^{int}u\) belong to \([1,n-1]\). On the \(n\)-grid, \(p_n(t_j)=(1+r)v(t_j)\), so the numerator tends to \((1+r)\|v\|_1\). Uniform continuity (split the circle into \(n\) periods) gives \(\int G(t)h(nt)\,dm(t)\to (\int G\,dm)(\int h\,dm)\) for continuous \(G,h\). The triangle inequality therefore gives
\[
 \limsup_{n\to\infty}\|p_n\|_1
    \le \mathbb E_\theta|r+\cos\theta|\,\|v\|_1+\frac{2}{\pi}\|w\|_1.
\]
Here
\[
 \mathbb E_\theta|r+\cos\theta|
   =\frac{2}{\pi}\big(\sqrt{1-r^2}+r\arcsin r\big)
   =\frac{2\beta}{\pi}(1+r).
\]
The first identity follows by splitting where \(\cos\theta=-r\); the second uses \(r=\sin\beta\) and \(\cos\beta=\beta\).

There exist such fixed polynomials \(u\) with \(\|w\|_1/\|v\|_1\) arbitrarily small. For \(0<q<1\) use a sufficiently long geometric-series truncation of
\[
 u_q(t)=i\,\frac{2q e^{-it}}{1-q e^{-it}}.
\]
Its imaginary part is the Poisson kernel \(P_q(t)\) minus one, of \(L^1\) norm at most \(2\); its real part is \(2q\sin t/(1-2q\cos t+q^2)\), of \(L^1\) norm \((2/\pi)\log((1+q)/(1-q))\), tending to infinity. For each \(q\) the truncation approximates uniformly, and contains only negative frequencies. First take \(n\to\infty\) for each such fixed polynomial, then let the ratio tend to zero. Formula (1) yields \(\liminf c_{n-1}\ge\pi/(2\beta)\), matching the upper bound.

## 3. A single witness family above \(\pi/2\) in every size

Take \(n\ge3\), \(g=\gcd(n,2)\), \(a=n/g\), \(b=(n-2)/g\), and choose \(\theta\) so that \(\cos(2a\theta)=(-1)^{a+1}\) (for example, \(0\) if \(a\) is odd, \(\pi/(2a)\) otherwise). Apply (1) to
\[
 p(t)=\cos(t+\theta)+\cos((n-1)t-\theta)
      =2\cos(nt/2)\cos((n-2)t/2-\theta).
\]
The grid formula reduces (1) to the quotient \(A/B\), where
\[
 A=\frac1n\sum_j|\cos(t_j+\theta)|,\qquad
 B=\int |\cos(nt/2)|\,|\cos((n-2)t/2-\theta)|\,dm(t).
\]
Use the absolutely convergent Fourier series
\[
 |\cos u|=\frac2\pi\left[1+2\sum_{k\ge1}
         \frac{(-1)^{k+1}\cos(2ku)}{4k^2-1}\right],
\]
obtained by integrating on the two half-periods where \(\cos u\) has a fixed sign. The grid keeps just indices divisible by \(a\), with signs alternating by the chosen phase:
\[
 A=\frac2\pi\left[1+2\sum_{j\ge1}
           \frac{(-1)^{j+1}}{4a^2 j^2-1}\right]
 \ \ge\ \frac2\pi\left[1+\frac{2}{4a^2-1}-\frac{2}{16a^2-1}\right].
\]
The product average defining \(B\) keeps only pairs \(k n=\ell(n-2)\), namely \(k=bj,\ell=aj\). The cosine-by-cosine pairing has factor \(1/2\); bounding its remaining phases in absolute value shows
\[
 B\le\frac{4}{\pi^2}\left[1+2\sum_{j\ge1}
     \frac{1}{(4a^2j^2-1)(4b^2j^2-1)}\right]
 \le\frac{4}{\pi^2}\left[1+\frac{2\,\zeta(4)}{(4a^2-1)(4b^2-1)}\right].
\]
The correction in the lower bound on \(A/(2/\pi)\) is strictly larger than that in the upper bound on \(B/(4/\pi^2)\), since
\[
 1-\frac{4a^2-1}{16a^2-1}>\frac34,\qquad
 \frac{\zeta(4)}{4b^2-1}\le\frac{\zeta(4)}3<\frac49,
\]
the last bound following from \(\zeta(4)<1+\int_1^\infty x^{-4}\,dx\). Therefore \(A/B>\pi/2\) for every \(n\ge3\).

## 4. Scope and prior

The finite scalar Toeplitz extension was known to Nikolskaya–Farforovskaya, *Toeplitz and Hankel matrices as Hadamard–Schur multipliers* (2004), with uniform constant \(3\), including non-self-adjoint matrices. Courtney–Sarason recorded the sharper self-adjoint bound \(2\sqrt2\) via Bakonyi–Timotin, *On an extension problem for polynomials* (2001), and exhibited finite \(N\) examples and infinitely many strict \(c_N>\pi/2\). Their characterization of minimum-norm inducers as alternating step functions already applies to each prescribed matrix. We determine the sharp dimension-uniform extension constant and all-size strict lower bound; we do not classify individual minimizers again or extend the sharp constant to non-self-adjoint Toeplitz matrices. Focused searches for the exact constant, the minimax title and the separate Questions 1 and 3 did not identify an earlier solution. The 2012 published question rather than the postulated bound in the preprint is the target.
