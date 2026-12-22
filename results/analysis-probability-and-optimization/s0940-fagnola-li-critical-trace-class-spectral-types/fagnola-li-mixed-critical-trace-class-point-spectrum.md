# The trace-class point spectrum for mixed stable–critical Gaussian drift

Research proof, 18 December 2026. Not externally refereed.

**Theorem.** Let \((\mathcal T_t)\) be an irreducible finite-mode Gaussian quantum Markov semigroup, with real drift matrix \(Z\). Assume
\[
s(Z)=0,\qquad \sigma(Z)\cap\{\operatorname{Re}z<0\}\ne\varnothing .
\]
Write \(E_c\) for the real spectral subspace associated to eigenvalues of zero real part, and \(Z_c=Z|_{E_c}\). Then the generator \(\mathcal L_*\) of the predual trace-class semigroup has point spectrum
\[
\sigma_{\rm p}(\mathcal L_*)=
\begin{cases}
\{\lambda\in\mathbb C:\operatorname{Re}\lambda<0\},& Z_c\text{ semisimple over }\mathbb C,\\
\varnothing,& Z_c\text{ not semisimple}.
\end{cases}
\tag{1}
\]
Thus in this mixed regime the presence of an imaginary-axis Jordan block, including at zero, exactly destroys the entire trace-class point spectrum. Jordan blocks on the stable subspace do not change the classification. No symmetry, absence of displacement, symplectic splitting, or commensurability of rotation frequencies is assumed.

**Exact prior and scope.** [Fagnola–Li, arXiv:2609.06957v1 (7 September 2026), §6](https://arxiv.org/html/2609.06957v1#S6) leave the nonperiodic critical spectrum and its spectral types open. Their revised [v2 (6 October 2026), Theorems 1.1 and 6.1](https://arxiv.org/html/2609.06957v2#S6.SS1) already give the closed left half-plane as the **full and approximate** spectrum for all mixed stable–critical drift, along with global full-spectrum results in the other regimes. [v2 §1.1 immediately below Table 1](https://arxiv.org/html/2609.06957v2#S1.SS1) expressly leaves the **point spectrum in the general mixed case** undetermined. This theorem answers that remaining item. The total-spectrum and approximate-spectrum results in v2 are not claimed anew. The stable-block power mechanism below is related to their Appendix B; the mixed construction needs a varying complex exponent in the critical coordinates and an exact trace-class realization. The authors' argument in v2 Appendix G for purely critical nonsemisimple drift provides a precedent for the no-eigenvector mechanism, extended here to mixed drift. Targeted searches by the exact question and terminology, the cited later version, and earlier quantum Ornstein–Uhlenbeck literature did not locate this mixed point-spectrum classification. No claim is made here about residual versus continuous spectrum.

## 1. Conventions and the no-eigenvector mechanism

Use the real phase-space convention of Fagnola–Li v2 §2. Let \(J\) be the usual symplectic matrix, \(C\ge0\) the diffusion matrix, \(\zeta\) the displacement vector, and \(E_t=e^{tZ}\). Thus
\[
T_t(W(z))=\phi_t(z)W(E_tz),\qquad
\phi_t(z)=\exp\!\left(-\tfrac12\int_0^t (E_u z)^T C E_u z\,du
 +\mathrm i\int_0^t\zeta^TE_u z\,du\right).
\tag{2}
\]
For \(Y\) trace class let \(\chi_Y(z)=\operatorname{Tr}(YW(z))\), continuous, bounded by \(\|Y\|_1\), and injective as a map of \(Y\). The predual identity is
\(\chi_{\mathcal T_{*t}Y}(z)=\phi_t(z)\chi_Y(E_tz)\).
In particular \(Y\) is an eigenvector of \(\mathcal L_*\) for \(\lambda\) exactly when that expression equals \(e^{t\lambda}\chi_Y(z)\) for every \(z,t\ge0\). For the nontrivial reverse implication, injectivity gives \(\mathcal T_{*t}Y=e^{t\lambda}Y\) in the trace class itself, so the defining difference quotient converges to \(\lambda Y\) in trace norm.

Use the real direct sum \(E_s\oplus E_c\) of the stable and critical subspaces; coordinates need not be symplectic. Under any such real change of basis \(Z\) transforms by similarity and the quadratic forms \(C,J\) by congruence. Irreducibility gives the strict complex Gramian condition for \(C_Z=C+\mathrm i(Z^TJ+JZ)\) in [Fagnola–Li v2 Proposition 2.2](https://arxiv.org/html/2609.06957v2#S2.SS3). In particular the real unit-time Gramian \(S_1=\int_0^1 E_s^T C E_s\,ds\) (here \(s\) denotes integration time) is positive definite. Splitting into unit time blocks yields, with \(c_1>0\),
\[
-2\log|\phi_t(z)|\ \ge\ c_1\sum_{j=0}^{\lfloor t\rfloor-1}|E_j z|^2 .
\tag{3}
\]

If \(Z_c\) is not semisimple, write its commuting real Jordan decomposition \(Z_c=D+N\), with \(D\) semisimple purely imaginary and \(N\ne0\) nilpotent. The groups \(e^{tD}\) and \(e^{-tD}\) are uniformly bounded. For any \(z=s+c\) with \(Nc\ne0\), the vector \(e^{jN}c\) is a polynomial in \(j\) with nonzero leading coefficient of some degree \(k\ge1\), hence \(|E_j z|\ge c_z j^k\) for sufficiently large \(j\). Use norm equivalence for the block coordinates, or the bounded projection onto \(E_c\), so the stable component cannot cancel this. Equation (3) makes \(|\phi_t(z)|\le\exp(-c'_z t^{2k+1})\) for large \(t\). The boundedness of \(\chi_Y(E_t z)\) and the eigen-equation then force \(\chi_Y(z)=0\). These \(z\) form an open dense set; continuity and injectivity give \(Y=0\) for every putative eigenvalue.

In the semisimple case, for every \(z\) with \(c\ne0\) the norms \(|E_j z|\) are instead bounded below by a positive constant depending on \(c\). Thus (3) gives exponential attenuation on this open dense set, excluding eigenvalues with \(\operatorname{Re}\lambda\ge0\) by the same argument. It remains to realize all \(\operatorname{Re}\lambda<0\) as actual eigenvalues.

## 2. A faithful Gaussian gauge for the semisimple mixed case

In block coordinates write \(Z=Z_s\oplus Z_c\), and let \(K\) be the compact group closure of \(e^{tZ_c}\), \(t\in\mathbb R\). Let \(\bar C_c=\int_K k^T C_{cc}k\,dk\) and \(\bar b_c=\int_K k^T\zeta_c\,dk\) be the Haar averages; extend them by zero on the stable block, writing \(\bar C,\bar b\). They are invariant under \(E_t\). Also \(\bar C_c>0\): if the Haar average vanished at a nonzero \(c\), the continuous nonnegative integrand would vanish on the entire group orbit, contradicting \(S_1>0\) on the vector \((0,c)\).

There are real symmetric \(Q\) and a real vector \(b\) with
\[
C=\bar C-(Z^TQ+QZ),\qquad \zeta=\bar b-Z^T b .
\tag{4}
\]
For \(Q_{ss}\) take \(\int_0^\infty e^{tZ_s^T}C_{ss} e^{tZ_s}\,dt\). The off-diagonal block equation has a unique solution by the Sylvester criterion (all sums of eigenvalues from \(Z_s^T,Z_c\) have negative real part). On the critical block the infinitesimal action on symmetric matrices is semisimple, the Haar average is exactly projection onto its kernel, and the right side of the corresponding equation has zero such projection. This solves the critical block equation modulo invariant symmetric forms. The linear equation for \(b\) follows from the same decomposition on vectors, with \(Z_s^T\) invertible.

Moreover \(Q\) can be chosen **strictly physical**: \(Q+\mathrm iJ>0\). Indeed the stable restriction obeys
\[
Q_{ss}-\mathrm iJ_{ss}
=\int_0^\infty e^{tZ_s^T}(C_Z)_{ss}e^{tZ_s}\,dt>0 .
\]
The identity integrates the derivative of \(e^{tZ_s^T}J_{ss}e^{tZ_s}\) and the strict inequality follows already from the full strict unit-time quantum Gramian restricted to \(E_s\). Complex conjugation gives the plus sign as well. On the critical block add to \(Q_{cc}\) a sufficiently large multiple of a positive \(K\)-invariant quadratic form (for example \(\bar C_c\)). The mixed blocks stay fixed, so the Schur complement yields \(Q+\mathrm iJ>0\) on the full complexified phase space. Positivity transfers back to the original phase coordinates by congruence. Thus
\[
\chi_0(z)=\exp(-z^TQz/2+\mathrm i b^Tz)
\]
is the characteristic function of a faithful Gaussian state, by the covariance criterion of Fagnola–Li v2 §2.1. It need not be an invariant state. Integrating (4) gives the exact gauge identity
\[
\phi_t(z)\chi_0(E_t z)=
\chi_0(z)\exp\bigl(t[-c^T\bar C_c c/2+\mathrm i\bar b_c^T c]\bigr).
\tag{5}
\]

Choose a stable eigenvalue \(\gamma\) of \(Z_s\) and a nonzero complex linear eigenfunctional \(l\) with \(l(e^{tZ_s}s)=e^{t\gamma}l(s)\). The real quadratic \(q_s(s)=|l(s)|^2\) has rank one or two and \(q_s(e^{tZ_s}s)=e^{2t\operatorname{Re}\gamma}q_s(s)\). For a given \(\operatorname{Re}\lambda<0\), choose a smooth nonzero \(K\)-invariant cutoff \(\eta(c)\), compactly supported near zero such that
\[
a(c)=\frac{\lambda+c^T\bar C_c c/2-\mathrm i\bar b_c^Tc}{2\operatorname{Re}\gamma}
\quad\text{satisfies}\quad \operatorname{Re}a(c)\ge a_0>0
\]
on a neighborhood of its support. For example \(\eta\) can be a smooth cutoff in \(c^T\bar C_c c\). Define \(g(s,c)=q_s(s)^{a(c)}\eta(c)\) using the real logarithm for a positive base, and set it to zero on \(q_s=0\) and off the cutoff support. This defines a continuous nonzero function. Invariance of \(a,\eta\) in the critical variable and the exact stable scaling give
\[
g(E_t z)=e^{t(\lambda+c^T\bar C_c c/2-\mathrm i\bar b_c^Tc)} g(z).
\tag{6}
\]
Equations (5)–(6) give the desired eigenfunction identity for \(\chi_0g\); it remains essential to exhibit it as the characteristic function of a trace-class operator.

## 3. Trace-class realization for the varying exponent

In the original Euclidean coordinates choose \(\varepsilon>0\) small enough that \(Q-\varepsilon I+\mathrm iJ>0\), possible by the strict gap. Let \(\rho_-\) be the Gaussian density with covariance \(Q-\varepsilon I\) and phase \(\mathrm i b^Tz\). We show that
\[
h(z)=\exp(-\varepsilon|z|^2/2)\,g(z)
\tag{7}
\]
is a Fourier transform of an \(L^1\) function. The fixed linear coordinate change to arrange \(q_s(s)=|x|^2\) with \(x\in\mathbb R^r\), \(r=1\) or 2, does not affect this property. Use remaining stable variables \(y\) and the critical variable \(c\). In these coordinates the Gaussian factor is a strictly decaying positive-definite Gaussian on all variables.

Away from \(x=0\) (with a smooth cutoff) the function is Schwartz: the compact critical support keeps the complex exponent bounded, and derivatives in \(c\) cost only powers of \(\log |x|\), absorbed at infinity by the Gaussian. Near \(x=0\) use a smooth dyadic partition of annuli \(|x|\asymp 2^{-j}\), \(j\ge0\), with each cutoff a rescaling of a fixed annular function. Let \(h_j\) denote the corresponding summand. After rescaling just \(x=2^{-j}X\), the singular factor is
\[
2^{-2j a(c)}|X|^{2a(c)}.
\]
In the fixed annulus all derivatives through any fixed order \(M\) are bounded in \(L^2(X,y,c)\) by \(C_M(1+j)^M 2^{-2j a_0}\), including the other factors: derivatives in \(c\) give at most polynomial factors in \(j\), \(c\) lies in a fixed compact set, and the Gaussian and its derivatives have a uniform Gaussian bound in \(y\) for \(X,c\) in these bounded sets. For an integer \(M>d=(2d)/2\), Cauchy–Schwarz with the Fourier weight \((1+|\xi|^2)^{-M/2}\) and Plancherel bound the \(L^1\) norm of the inverse Fourier transform by a constant times the \(H^M\) norm. The \(L^1\) inverse-Fourier norm is unchanged by the partial rescaling in \(x\). Consequently the inverse transforms of \(h_j\) are summable in \(L^1\); together with the Schwartz part they realize \(h\). The Fourier series of pieces converges uniformly by the \(L^1\) bound and agrees off \(x=0\), hence everywhere by continuity.

Equivalently \(h(z)=\int_{\mathbb R^{2d}} e^{2\mathrm i\,w^TJ z}\,k(w)\,dw\) for some \(k\in L^1\), by an invertible linear change of Fourier variables. The Weyl relations now give a trace-class Bochner integral
\[
Y=\int_{\mathbb R^{2d}} k(w)\,W(w)\rho_- W(w)^*\,dw,\qquad
\chi_Y(z)=h(z)\chi_{\rho_-}(z)=\chi_0(z)g(z).
\]
For existence of the integral, Weyl conjugation is trace-norm continuous on a fixed trace-class density (approximate by finite rank and use strong continuity); its trace norm is one, and \(k\) is integrable. The sign of the displayed phase follows from \(W(w)^*W(z)W(w)=e^{2\mathrm i w^TJz}W(z)\). Finally \(Y\ne0\) because its characteristic function is not identically zero. By (5)–(6) and the exact domain argument in §1, \(Y\in D(\mathcal L_*)\) and \(\mathcal L_*Y=\lambda Y\). This proves all of (1).
