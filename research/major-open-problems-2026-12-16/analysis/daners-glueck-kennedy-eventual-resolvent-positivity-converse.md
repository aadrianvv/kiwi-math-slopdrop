# Eventual resolvent positivity does not imply eventual semigroup positivity

Research proof, 18 December 2026. Not externally refereed.

**Theorem.** The implication asked by Daners–Glück–Kennedy in §10(d) is false. The minimum dimension of a matrix counterexample is **four**. In finite dimensions the implication does hold if the generator has real spectrum, in every dimension. Nevertheless on \(\ell^2(\mathbb N_0)\) there is a **bounded self-adjoint** generator of a norm-analytic contraction semigroup, with irreducible lattice action, a dominant isolated simple spectral bound, and a positive rank-one lower bound for the resolvent throughout a fixed right neighborhood of the spectral bound, for which a single positive orbit has infinitely many negative coordinates at every positive time.

**Exact target and priority.** [Daners–Glück–Kennedy, *Eventually and asymptotically positive semigroups on Banach lattices*, arXiv:1511.05294v1, §10(d)](https://arxiv.org/pdf/1511.05294v1#page=38), published [JDE 261 (2016), 2607–2649](https://doi.org/10.1016/j.jde.2016.05.007), ask whether individual eventual positivity of the resolvent at a dominant spectral bound implies individual eventual positivity of the semigroup, possibly with additional regularity. Dominance here means no other spectral value has that real part. Their Example 7.1(a) assumes only positivity of the spectral projection (its resolvent does not pass the test); 7.1(b) gives failure in the reverse direction. [Daners–Glück 2017, §2 and Corollary 3.2](https://doi.org/10.1017/S0004972717000260) discuss domination and smoothing and obtain positive eigenvectors from eventual resolvent positivity. [Daners–Glück 2018](https://arxiv.org/abs/1801.05179) gives uniform eventual-semigroup-positivity criteria that require stronger smoothing hypotheses. [Arora–Glück 2023, §5](https://arxiv.org/pdf/2204.00146#page=16) compare resolvents with Cesàro means rather than individual semigroup operators. [Arora–Glück, *Semigroup Forum* 2025](https://doi.org/10.1007/s00233-025-10519-0) concern spectral/asymptotic analysis under assumptions including eventual semigroup positivity, not the converse proved false here. The [2025–26 ISEM 29 lecture notes, §§6.1, 13.1–2](https://fan.uni-wuppertal.de/fileadmin/mathe/reine_mathematik/funktionalanalysis/glueck/Sonstiges/2025-10_ISEM29/lecture_notes/ISem_29__Up_to_Chapter_13.pdf) distinguish individual and uniform positivity and include strong positivity criteria with smoothing. Targeted searches of these sources and the exact question did not find the following counterexamples or the sharp matrix dimension result. No assertion here removes the smoothing hypotheses of the positive criteria.

## 1. A four-dimensional normal matrix

Let
\[
C=\tfrac1{10}\begin{pmatrix}4&5&1\\1&4&5\\5&1&4\end{pmatrix},
\qquad B=-C^{-1},\qquad A=0\oplus B.
\]
The circulant \(C\) has eigenvalues \(1,(1\pm2\sqrt3\,\mathrm i)/10\). Thus \(B\) has eigenvalues \(-1,-10/13\pm (20\sqrt3/13)\mathrm i\), making \(s(A)=0\) a dominant simple eigenvalue. The resolvent of \(B\) at zero is the entrywise strictly positive matrix \(C\); by continuity it remains strictly positive for all sufficiently small positive real \(\lambda\). Hence \(R(\lambda,A)=\lambda^{-1}\oplus R(\lambda,B)\ge0\) uniformly over a right-hand interval.

The three diagonal entries of \(e^{tB}\) are all equal, because it is circulant, so each is one third its trace:
\[
\frac{e^{-t}+2e^{-10t/13}\cos(20\sqrt3\,t/13)}3.
\]
This is negative along the unbounded sequence with cosine \(-1\). A basis vector in the \(B\)-block therefore violates individual eventual positivity. In particular finite dimension, normality, analyticity, boundedness and a simple isolated dominant spectral value, jointly, do not restore the bare converse.

## 2. The real-spectrum matrix converse and minimal dimension

Let \(A\) be a real finite matrix with real spectrum and \(R(\lambda_0,A)=C\ge0\) for some \(\lambda_0>s(A)\). If the assumption is instead individual eventual positivity at \(s(A)\), choose \(\lambda_0\) by taking the minimum of the finitely many right intervals obtained by applying that assumption to the coordinate basis. Every eigenvalue of \(C\) is strictly positive and real, since it is \(1/(\lambda_0-a)\) for a real eigenvalue \(a\) of \(A\).

Fix a scalar entry \(g(z)=[(zI-C)^{-1}]_{ij}\). If it is nonzero, it has a pole, since it is rational and tends to zero at infinity. Call its largest pole \(\mu>0\) and its order \(k\). Its expansion at infinity is \(\sum_{\ell\ge0}(C^\ell)_{ij} z^{-\ell-1}\). As every actual pole is positive real, this entry's expansion converges for \(|z|>\mu\), even if other entries have larger poles. All coefficients are nonnegative, so approaching its largest pole from the right proves the leading coefficient at \((z-\mu)^{-k}\) is strictly positive.

The transformation \(A=\lambda_0 I-C^{-1}\) gives, for \(z=(\lambda_0-\lambda)^{-1}\),
\[
R(\lambda,A)=z^2 R(z,C)-zI.
\tag{1}
\]
It maps positive \(z\) to real \(\lambda=\lambda_0-1/z\) increasingly, and \(dz/d\lambda=z^2>0\) at every pole. Thus the rightmost pole of \([R(\lambda,A)]_{ij}\) has positive leading coefficient. There is no new pole at \(\lambda_0\) (a resolvent point of \(A\)); the subtracted term in (1) is analytic at the other finite poles. If \(g\equiv0\) then \(i\ne j\) (a diagonal entry has \(z^{-1}\) leading term), and the exponential entry is identically zero by (1) and the resolvent–exponential partial-fraction identity. In the nonzero case that identity gives leading asymptotic \(c\,t^{k-1}e^{t(\lambda_0-1/\mu)}/(k-1)!\) with \(c>0\); all other terms have smaller exponent or lower polynomial degree. Thus each nonzero entry is eventually positive, and the whole matrix is eventually nonnegative.

For dimension at most three, the only remaining case is a nonreal pair in the spectrum. Then \(C\ge0\) must be irreducible: otherwise its Frobenius block decomposition has all diagonal blocks of size at most two, and a nonnegative \(2\times2\) matrix has real eigenvalues by discriminant \((c_{11}-c_{22})^2+4c_{12}c_{21}\ge0\). If \(s=s(A)\) is dominant, \(r(C)=1/(\lambda_0-s)\), because for any other spectral value \(a\), \(|\lambda_0-a|>\lambda_0-s\). This observation keeps the Perron root at the correct original spectral value. By Perron–Frobenius it has a strictly positive spectral projection, the same projection as that of \(A\) at \(s\) under the resolvent transform, and the eigenvalue is simple. Dominance gives \(e^{-ts}e^{tA}\to P>0\) entrywise. Thus there is no counterexample in dimension at most three, proving sharpness.

## 3. A self-adjoint, positivity-improving resolvent counterexample

On the complex Hilbert lattice \(\ell^2(\mathbb N_0)\) let \(S e_j=e_{j+1}\), and set
\[
C=3I+S+S^*+2(e_0\otimes e_0),\qquad A=\lambda_0 I-C^{-1},\qquad\lambda_0=\frac2{11}.
\tag{2}
\]
The unperturbed Jacobi matrix \(3I+S+S^*\) has spectrum \([1,5]\), by the sine transform. The positive rank-one perturbation preserves essential spectrum and introduces at most one eigenvalue above 5 by min–max, with none below 1 by order. Direct substitution gives the strictly positive eigenvector \(v=(2^{-j})_{j\ge0}\) with eigenvalue \(11/2\), simple by recurrence. In particular \(\|C\|=11/2\), and \(A\) is bounded self-adjoint nonpositive, with isolated simple \(s(A)=0\) and remaining spectrum \([\lambda_0-1,\lambda_0-1/5]\). Its semigroup is a contraction and norm analytic. For \(0<\lambda<\lambda_0\),
\[
R(\lambda,A)=C[I-(\lambda_0-\lambda)C]^{-1}
=\sum_{j\ge0}(\lambda_0-\lambda)^j C^{j+1}
\tag{3}
\]
in operator norm, with all terms nonnegative. Since the nearest-neighbor path on \(\mathbb N_0\) is connected, each entry is strictly positive. The semigroup has no nontrivial invariant closed lattice ideal: such an ideal would be invariant under its Laplace transform \(R(\lambda_0,A)=C\), which is impossible for a nonempty proper coordinate subset by nearest-neighbor adjacency.

In fact let \(\eta=\lambda_0/2=1/11\) and \(u_j=\eta^j\). For \(0<\lambda<\lambda_0/2\), the term \(j=|n-m|-1\) in (3) for \(n\ne m\) gives \(R(\lambda,A)_{nm}\ge\eta^{|n-m|}\), using the path of length \(|n-m|\); the diagonal case follows from \(C_{nn}\ge3\). Hence \(R(\lambda,A)\ge u\otimes u\), with a fixed quasi-interior \(u\). The spectral projection \(v\otimes v/\|v\|^2\) also dominates a positive multiple of \(u\otimes u\).

It remains to prove that the positive input \(e_0\) never has a nonnegative output at any \(t>0\). Fix \(t>0\), put \(f_t(\xi)=\exp(-t/\xi)\), and ignore the positive factor \(e^{t\lambda_0}\) in \(e^{tA}\). Parametrize a contour by \(\xi(w)=3+w+w^{-1}\) and \(|w|=\rho\), with
\[
\beta=\frac{3-\sqrt5}{2}<\rho<\frac12 .
\]
The image is an ellipse traversed clockwise by counterclockwise \(w\): its real extremes are \(3\pm(\rho+\rho^{-1})\). Its left endpoint is strictly positive (since \(\rho>\beta\)), and its right endpoint strictly exceeds \(11/2\) (since \(\rho<1/2\)). Thus it surrounds the full spectrum of \(C\), including the isolated eigenvalue, but not the singularity \(\xi=0\) of \(f_t\). At such a \(\xi\), the square-summable solution of the resolvent recurrence is a multiple of \(w^n\); the boundary equation at \(n=0\) gives
\[
[R(\xi(w),C)]_{n0}=\frac{w^{n+1}}{1-2w}.
\]
Functional calculus, reversing the orientation in \(w\), therefore gives the exact coefficient
\[
[f_t(C)e_0]_n
  =\frac{1}{2\pi\mathrm i}\oint_{|w|=\rho}
       w^{n-1}\frac{1-w^2}{1-2w}\exp\!\left(-\frac{t}{3+w+w^{-1}}\right)dw
  =[w^{-n}]H_t(w).
\tag{4}
\]
Here \(H_t\) denotes the displayed integrand without \(w^{n-1}\), viewed on the annulus \(\beta<|w|<1/2\).

Write \(H_t(w)=\sum_{k\in\mathbb Z} h_k w^k\) and \(P_+(w)=\sum_{k\ge1}h_k w^k\), holomorphic on \(|w|<1/2\). Then \(G_t(z)=\sum_{n\ge0}h_{-n}z^n\) is holomorphic on \(|z|<1/\beta\), and on the common annulus it equals \(H_t(1/z)-P_+(1/z)\). The point \(w=-\beta\) is an essential singularity of \(H_t\) for every \(t>0\): the reciprocal \(1/\xi(w)\) has a simple pole there and the rational prefactor is analytic nonzero there. Since \(P_+\) is analytic there, this is an essential singularity of the negative Laurent part. Thus \(G_t\) has exact radius \(1/\beta\), with a singularity at \(-1/\beta\). But \(H_t\) is analytic at \(+\beta\), so \(G_t\) extends analytically through \(+1/\beta\).

For completeness, an eventually nonnegative real coefficient sequence of a power series of finite positive radius \(r\) cannot have this property. Subtract its finitely many initial coefficients as a polynomial; this leaves its radius and analyticity at \(r\) unchanged, and makes all coefficients nonnegative. If the resulting function is analytic near \(r\), take a positive \(x<r\) close enough that its Taylor expansion at \(x\) converges to a positive point \(y>r\). Each Taylor coefficient at \(x\) is nonnegative, and expanding the derivatives by the original series and using monotone summation gives \(\sum a_n y^n=\sum g^{(k)}(x)(y-x)^k/k!<\infty\), a contradiction. Apply this Pringsheim argument to \(G_t\), whose coefficients are real by (4). It has infinitely many negative coefficients for every \(t>0\). This completes the infinite-dimensional counterexample even with the strong bounds in (3).