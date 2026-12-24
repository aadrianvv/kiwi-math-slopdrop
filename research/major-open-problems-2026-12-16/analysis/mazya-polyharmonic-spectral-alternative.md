# The polyharmonic spectral alternative (Maz’ya, Problem 37)

Research draft, 18 December 2026. Independently checked in draft. Priority is not certified.

[Problem 37 in Vladimir Maz’ya, *Seventy Five (Thousand) Unsolved Problems in Analysis and Partial Differential Equations*, IEOT 90:25 (2018), §5.16, p. 21](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=21) asks whether, for \(m>1\), \(2m\le n\), and every locally integrable nonnegative \(q\) on \(\mathbb R^n\),
\[
0\in\sigma((-\Delta)^m+q)\quad\Longrightarrow\quad
\sigma_{\rm ess}((-\Delta)^m+q)=[0,\infty).
\]
The answer is affirmative. The proof works in every dimension \(n\ge1\) and for every real \(m>0\), for the standard nonnegative quadratic-form realization. Maz’ya credits Putnam and Glazman in the Laplacian case and Yafaev's 1971 paper in the range \(2m>n\). The original 1971 reference and its 1973 sequel are bibliographically traceable; the dimension range historically credited here is that stated in Maz’ya’s primary problem statement. Yafaev's sequel, *On the spectrum of the perturbed polyharmonic operator II*, Problemy Mat. Fiz. 6 (1973), 142–148, is [bibliographically confirmed](https://www.mathnet.ru/links/0fc7bb81bc6e12f1c55086f23d28d845/faa2043.pdf#page=12), but its full statement was not available for comparison. [Schechter (1976)](https://doi.org/10.1112/S0025579300006203) studies adjacent sufficient conditions for half-line spectrum. This note does not claim a first proof or definitive priority.

## 1. The form and a zero-energy sequence

Use the unitary Fourier transform with phase \(e^{-ix\cdot\xi}\), and set \(p(\xi)=|\xi|^{2m}\). Write \(H\) for the nonnegative self-adjoint operator of the closed form
\[
h(u,w)=\int p(\xi)\widehat u(\xi)\overline{\widehat w(\xi)}\,d\xi
       +\int q(x)u(x)\overline{w(x)}\,dx
\]
on \(H^m(\mathbb R^n)\cap L^2(q(x)\,dx)\), or on the closure of \(C_c^\infty\) in its form norm. The proof applies to both choices, with no equality of the two form domains needed. The intersection form is closed as a sum of the closed nonnegative Fourier-multiplier and multiplication forms, and it is densely defined because compactly supported smooth functions belong to it. This is the nonnegative form/Friedrichs interpretation of the differential expression, not a claim about arbitrary distributional self-adjoint realizations. Throughout, \( \|w\|_h^2=\|w\|_2^2+h(w,w)\).

There is no zero eigenfunction: \(h(u,u)=0\) forces \(\widehat u\) supported on the Lebesgue-null set \(\{0\}\). If \(0\in\sigma(H)\), choose a unit \(u_j\) from the range of the spectral projection \(E_H([0,1/j])\). These ranges are nonzero and the projections converge strongly to \(E_H(\{0\})=0\), so \(u_j\rightharpoonup0\). Both nonnegative terms in \(h(u_j,u_j)\) are at most \(1/j\).

## 2. Modulation and the resolvent Weyl criterion

Given \(\lambda\ge0\) choose \(k\in\mathbb R^n\) with \(|k|^{2m}=\lambda\), and set \(v_j(x)=e^{ik\cdot x}u_j(x)\). These are weakly null unit vectors. Modulation preserves the form domain, including the closure choice: it preserves \(C_c^\infty\), the potential norm, and acts boundedly on the form norm by \(1+p(\xi+k)\le C_k(1+p(\xi))\).

For all \(w\) in the form domain, Cauchy–Schwarz on the free and potential parts separately yields
\[
|h(v_j,w)-\lambda\langle v_j,w\rangle|
\le \left( B_j+\|\sqrt q\,u_j\|_2\right)\|w\|_h,\qquad
B_j^2=\int\frac{|p(\xi+k)-\lambda|^2}{1+p(\xi+k)}
                    |\widehat u_j(\xi)|^2\,d\xi .
\]
In fact, the free pairing uses \(\widehat v_j(\xi+k)=\widehat u_j(\xi)\) and the factor \((1+p)^{1/2}\) on the test Fourier transform; the potential pairing uses \(|v_j(x)|=|u_j(x)|\).

We have \(B_j\to0\). The displayed integrand weight is continuous and vanishes at \(\xi=0\). Globally it is bounded by \(C_{k,\lambda}(1+|\xi|^{2m})\), since \(|s-\lambda|^2/(1+s)\le C_\lambda(1+s)\) for \(s\ge0\). On \(|\xi|\ge\delta>0\), its integral is therefore at most \(C_{k,\lambda}(1+\delta^{-2m})/j\). On \(|\xi|<\delta\), bound by the local supremum of the weight times \(\|u_j\|_2^2=1\), then let \(\delta\downarrow0\) after taking \(\limsup_j\).

For clarity, this form estimate need not assert \(v_j\in D(H)\). Put \(R=(H+1)^{-1}\). For any \(z\in L^2\), the test \(w=Rz\) has \(\|w\|_h=\|(H+1)^{-1/2}z\|_2\le\|z\|_2\), and the form identity gives
\[
h(v_j,Rz)-\lambda\langle v_j,Rz\rangle
=\langle v_j-(1+\lambda)Rv_j,z\rangle.
\]
Consequently \(\|v_j-(1+\lambda)Rv_j\|_2\to0\). The ordinary bounded self-adjoint Weyl criterion gives \((1+\lambda)^{-1}\in\sigma_{\mathrm{ess}}(R)\). Since this value is positive, spectral mapping by \(t\mapsto(1+t)^{-1}\) gives \(\lambda\in\sigma_{\mathrm{ess}}(H)\): equivalently every sufficiently small spectral neighborhood of the resolvent value has infinite rank, and its inverse image is a spectral neighborhood of \(\lambda\). Nonnegativity of \(H\) gives equality with the half-line.
