# A sphere puncture separates the two Turán constants

17 December 2026. Research draft, independently proof-checked.

Let \(B_2\subset\mathbb R^3\) be the open ball of radius 2, \(S_a=\{x:|x|=a\}\), and \(\Omega_a=B_2\setminus S_a\). For a centrally symmetric bounded open \(\Omega\) containing 0, let \(T(\Omega)\) be the supremum of \(\int f\) over real continuous positive definite \(f\) with \(f(0)=1\) and \(f=0\) on \(\mathbb R^3\setminus\Omega\). Let \(T_{\rm int}\) require in addition that the closed support of \(f\) lie in \(\Omega\). Finally let \(T_{\rm clos}\) require that \(f\) be a limit in Fourier algebra norm \(\|g\|_A=\|\widehat g\|_1\) of functions whose closed supports lie in \(\Omega\); these approximants need not be positive definite. Thus \(T_{\rm int}\le T_{\rm clos}\le T\).

**Theorem.** For \(a=1\) and for every \(a<2\) sufficiently close to 2,
\[
 T_{\rm int}(\Omega_a)\le T_{\rm clos}(\Omega_a)<T(\Omega_a).
\]
As \(L=2-a\downarrow0\), the difference \(T(\Omega_a)-T_{\rm clos}(\Omega_a)\) is of order \(L\), and the unrestricted constant has the expansion
\[
 T(\Omega_a)=\frac{4\pi}{3}-(4\pi-8)L+o(L).
\]
The strict upper bound in fact holds even for the larger subclass of \(T(\Omega_a)\) on which the derivative of the spherical mean at radius \(a\) vanishes.

This answers the scalar support-versus-vanishing question in the negative, not just approximation of individual functions. Kolountzakis–Révész, *Turán's extremal problem for positive definite functions on groups* (J. London Math. Soc. 74 (2006), §1.1 final paragraph; [author preprint p. 7](https://arxiv.org/pdf/math/0312218#page=7)), discuss inability to move supports into general domains without losing the integral. Mavroudis (2013), [§1.2](https://link.springer.com/article/10.1007/s13373-013-0039-x), asks the uniform approximation question and proves positive results for strictly star-shaped sets and some separated components. The exact original scalar comparison is stated, with no strict example known, by Kolountzakis–Lev–Matolcsi, [*The Turán and Delsarte problems and their duals*, §7.1](https://arxiv.org/pdf/2510.10172#page=27), where \(T_{\rm int}\) is called \(T_0\). Broucke–Révész, [*Duality for the Turán problem on locally compact Abelian groups*, pp. 16–17](https://arxiv.org/pdf/2612.03944#page=16), use \(T_{00}, T_0,T\) (their \(T_0\) uses the \(SW\) closure, which is stronger than \(A\) convergence). Their Problem 4.6 asks about specifically \(a=1\); §4 also gives the strict gap at that precise radius in dimension three, and an exact scalar formula for the unrestricted optimum. The general half-radius root-sum factorization predates this argument (Rudin–Efimov; see [Efimov](https://www.mathnet.ru/eng/timm877)); here the exact radial and first-harmonic reduction gives the optimizing constraints. Classical Schwartz nonsynthesis for a sphere supplies a derivative functional but does not alone prove a gap of extremal integrals.

## 1. Radial half-ball reduction

Rotation averaging preserves positivity, the integral, \(f(0)\), vanishing on the complement, and the derivative of the spherical mean. It preserves interior support since every rotation has the same distance from the rotationally invariant forbidden set. We may therefore work with real radial \(f\). Define \(\widetilde h(x)=\overline{h(-x)}\). Each real radial continuous positive definite \(f\) supported in \(\overline{B_2}\) has a representation
\[
 f=h_0*\widetilde h_0+\sum_{j=1}^3 h_j*\widetilde h_j,\qquad
 h_0(r\omega)=\frac{v(r)}{\sqrt{4\pi}\,r},\qquad
 h_j(r\omega)=\frac{\omega_j w(r)}{\sqrt{4\pi}\,r}\quad(1\le j\le3),
 \tag{1}
\]
where \(v,w\in L^2(0,1;\mathbb C)\) and the functions \(h_j\) vanish outside the unit ball. Conversely any \(v,w\) in that space give a radial continuous positive definite \(f\) with this support and
\[
 f(0)=\|v\|_2^2+\|w\|_2^2,\qquad
 \int_{\mathbb R^3} f=4\pi\left|\int_0^1 r v(r)\,dr\right|^2. \tag{2}
\]
The real-valuedness of the sum in (1) follows from radiality and the Hermitian symmetry of the correlations. These normalizations follow by one spherical integration and \(\sum_j\omega_j^2=1\).

For (1), use \(\widehat f(\xi)=F(|\xi|)\), where \(F(z)=\widehat f(z,0,0)\) is even entire of exponential type at most \(4\pi\) under the \(e^{-2\pi i x\cdot \xi}\) convention. Bochner and Plancherel/Fourier inversion give \(F\ge0\) on \(\mathbb R\) and \(\int_0^\infty F(r)r^2\,dr<\infty\); also \(F\in L^1(\mathbb R)\). The one-dimensional Boas–Kac–Krein factorization gives an entire \(U\), the Fourier transform of an \(L^2\) function supported in \([-1,1]\), with \(F(t)=|U(t)|^2\) for real \(t\). In this form it applies to the inverse one-dimensional Fourier transform of \(F\), which is continuous positive definite and supported in \([-2,2]\) by the one-dimensional Paley–Wiener theorem. See [Ehm–Gneiting–Richards, Trans. AMS 356 (2004), opening theorem](https://doi.org/10.1090/S0002-9947-04-03502-0). Taking even and odd parts,
\[
 F(t)=|U_e(t)|^2+|U_o(t)|^2.
\]
In three variables, use the frequency profiles \(U_e(|\xi|)\) and \(\xi_j U_o(|\xi|)/|\xi|\). Their sum of modulus squares is \(F(|\xi|)\), hence each is square integrable. They are entire in complex vectors \(z\), since the radial scalar power series of \(U_e(s)\) and \(U_o(s)/s\) have only even powers. Since \(|\Im\sqrt{\sum z_j^2}|\le |\Im z|\), their growth is at most \(C(1+|z|)e^{2\pi|\Im z|}\); for the quotient use entire regularity near \(s=0\) and \(1/|s|\le1\) otherwise. The Paley–Wiener–Schwartz support theorem puts their inverse transforms in the unit ball. The first is radial and the latter vector transforms equivariantly under all orthogonal maps. Its angular dependence is thus \(\omega_j\) times a common radial profile: this holds first on truncating the frequency radius, by integrating against the sphere and invariance under the stabilizer of \(\omega\), and then in \(L^2\). This proves (1).

## 2. The two constraints become a Volterra form and a reflection form

Take \(1<a<2\) and \(L=2-a\). The normalized spherical translation operator on \(h_0\) has radial kernel \((2ar)^{-1}\int_{|a-r|}^{a+r} t h_0(t)\,dt\) at radius \(r>0\). For the first harmonics it includes the factor
\[
 P_a(r,t)=\frac{r^2+t^2-a^2}{2rt},
\]
the cosine between the old and new radial directions. For example, this follows by fixing \(x=r\omega\), averaging \(h_j(x+a\eta)\) on the unit directions \(\eta\), changing \(t=|x+a\eta|\), and averaging the transverse components to zero. Integrating the correlations in (1), \(|r-t|\le1<a\) on the unit interval and the exact formula is
\[
 2a f(a)=\int_{\substack{0<r,t<1\\r+t>a}}
       \big(v(r)\overline{v(t)}+P_a(r,t)w(r)\overline{w(t)}\big)\,dr\,dt. \tag{3}
\]
When using scalar radial notation, \(f(a)\) here means \(f(ae_1)\). The integrals are real despite complex roots.

For \(X,Y\) in \((0,1)\), set \(V(X)=v(1-LX)\), \(W(X)=w(1-LX)\), and introduce real selfadjoint operators on complex \(L^2(0,1)\):
\[
 (Jb)(X)=\int_0^{1-X}b(Y)\,dY,\quad
 (Rb)(X)=b(1-X),\quad
 Q(V,W)=\langle JV,V\rangle-\langle JW,W\rangle,\quad
 D(V,W)=\langle RV,V\rangle-\langle RW,W\rangle.
\]
The domain in (3) becomes \(X+Y<1\), where \(P_a(r,t)=-1+O(L)\) uniformly. Taking \(a\uparrow2\), uniformly for any roots,
\[
 2a f(a)=L^2\{Q(V,W)+O(L)\|W\|_2^2\},\qquad
 \frac{d}{da}[2a f(a)]=L\{-D(V,W)+O(L)\|W\|_2^2\}. \tag{4}
\]
The derivative holds with \(v,w\) fixed, not with these functions varying in \(a\). To justify it for \(L^2\) roots, extend both by zero, change to \(z=r+t\), and use continuity of \(\int v(r)\overline{v(z-r)}\,dr\) by strong continuity of \(L^2\) translation. For the weighted \(w\) term write \(P_a=-1+(z^2-a^2)/(2rt)\); on the whole contributing region for \(a\) near the given point in \((1,2)\), \(r,t\) stay bounded away from zero. The correction has zero trace on \(z=a\) and its derivative can be integrated, by dominated convergence, yielding \(-\int_{r+t>a}(a/(rt))w(r)\overline{w(t)}\,dr\,dt\). The unweighted boundary integrals are exactly \(L\langle RV,V\rangle,L\langle RW,W\rangle\), and the correction is bounded by \(C L^2\|W\|_2^2\) uniformly as \(a\uparrow2\).

For nonspherical \(f\in A(\mathbb R^3)\), its spherical mean is \(\int\widehat f(\xi)\operatorname{sinc}(2\pi a|\xi|)\,d\xi\), where \(\operatorname{sinc}(t)=\sin(t)/t\) at all real \(t\), including its continuous value 1 at 0. Its derivative at \(a>0\) has the bounded Fourier multiplier \((\cos(2\pi a|\xi|)-\operatorname{sinc}(2\pi a|\xi|))/a\). It defines a bounded functional on \(A\). Compact interior support forces it to vanish, and so does an \(A\)-limit of interior-supported functions. This is the precise extra upper constraint used here.

## 3. Sharp limiting optimization and strict gap

We may ignore \(f\) of integral zero. Rescale the roots in (1), without changing the ratio \(\int f/f(0)\), and phase-rotate \(v\), so that \(\int_0^1 rv(r)\,dr=1/3\). For \(v_0(r)=r\), this gives the exact identity
\[
 E=\|v-v_0\|_2^2+\|w\|_2^2,\qquad
 \frac{\int f}{f(0)}=\frac{4\pi/9}{1/3+E}. \tag{5}
\]
If \(E=O(L)\), the rescaled shell functions \(V,W\) have bounded norms, and
\[
 E/L\ \ge\ \|V-1\|_2^2+\|W\|_2^2-O(L).
 \tag{6}
\]
Indeed restrict the energy to the shell \((1-L,1)\) and replace \(1-LX\) there by \(1\), using boundedness of \(V\). The value constraint \(f(a)=0\) gives \(Q=o(1)\) in (4), and the extra derivative constraint \(f'(a)=0\) gives \(D=o(1)\).

Put \(\ell=\pi/2,\ S(X)=\sin(\ell X),\ C(X)=\cos(\ell X)\). The spectrum of \(J\) is \(\lambda_k=(-1)^k/((k+1/2)\pi)\) for \(k\ge0\), with the corresponding orthogonal complete basis \(\cos((k+1/2)\pi X)\) of the mixed Neumann–Dirichlet interval Laplacian. This is also immediate by applying \(J\) to each basis function. In particular \((I+\ell J)S=1\) (integrate the sine directly), \(I+\ell J\ge (2/3)I\), and \(I-\ell J\) is nonnegative with kernel spanned by \(C\) and a positive spectral gap on \(C^\perp\). The square-completion identity is
\[
 \|V-1\|_2^2+\|W\|_2^2+\ell Q(V,W)
 =1-\frac{2}{\pi}
 +\langle(I+\ell J)(V-S),V-S\rangle
 +\langle(I-\ell J)W,W\rangle . \tag{7}
\]
With \(Q=0\) the minimum shell cost is therefore \(e_*=1-2/\pi\). Equality requires \(V=S\), \(W=\beta C\): the value constraint fixes \(|\beta|^2=4/\pi-1\), since \(\langle JC,C\rangle=1/\pi\) and \(\langle JS,S\rangle=4/\pi^2-1/\pi\). Every minimizer has
\[
 D(S,\beta C)
  =(1-|\beta|^2)\int_0^1 S(X)C(X)\,dX
  =\frac{2-4/\pi}{\pi}>0. \tag{8}
\]
This incompatibility is stable. If a sequence of bounded pairs has \(Q=o(1)\) and shell cost at most \(e_*+o(1)\), (7) shows \(V\to S\) strongly and \(\operatorname{dist}(W,\mathbb C C)\to0\). The constraint \(Q=o(1)\) fixes the approximate coefficient modulus squared to \(4/\pi-1+o(1)\). Consequently its \(D\) tends to the strictly positive value (8).

We now realize the limiting optimum with exact value zero in the original problem. For each sufficiently small \(L>0\), set \(v(1-LX)=S(X)\) and \(w(1-LX)=\beta_L C(X)\) on the shell. Put \(w=0\) and \(v(r)=c_L r\) below the shell. The single mean normalization in (5) uniquely determines \(c_L=1+O(L)\). The \(v\) coefficient in (3) is \(L^2\langle JS,S\rangle>0\) exactly; the \(w\) coefficient before \(\beta_L^2\) is \(L^2(-1/\pi+O(L))<0\). Thus choose the positive real \(\beta_L\) enforcing \(f(a)=0\) exactly; it tends to \(\sqrt{4/\pi-1}\). Formula (1), rescaled to \(f(0)=1\), is admissible for \(T\); it also vanishes at \(|x|=2\) by continuity and support. Its energy is \(L(e_*+o(1))\). In the other direction any admissible sequence with energy bounded by a constant times \(L\) has \(Q=o(1)\), so (6)–(7) force liminf \(E/L\ge e_*\); sequences with unbounded \(E/L\) cannot improve this. Thus the infimum of \(E\) for \(T\) is \(L(e_*+o(1))\). Formula (5) then gives the stated first-order expansion.

For the derivative-constrained problem, the liminf of the energy infimum divided by \(L\) is strictly greater than \(e_*\). Otherwise one could choose \(L_n\downarrow0\) and nearly infimizing roots with \(E/L_n\le e_*+o(1)\); (4), (6), (7), and (8) would give simultaneously \(D\to0\) and \(D\to(2-4/\pi)/\pi>0\). Hence some fixed \(\eta>0\) gives derivative-constrained energy at least \(L(e_*+\eta)\) for all sufficiently small \(L\). This proves a positive constant-times-\(L\) gap by (5). For a matching order upper bound, the normalized autocorrelation of an indicator of any ball of radius less than \(a/2\) has closed support strictly inside \(\Omega_a\). Taking radii up to \(a/2\) yields \(T_{\rm int}(\Omega_a)\ge(4\pi/3)(a/2)^3=4\pi/3-O(L)\). This completes the proof.

## 4. The precise unit-sphere question

For the particular set \(\Omega_1=B_2\setminus S_1\) from Broucke–Révész Problem 4.6, there is again a strict gap:
\[
 T_{\rm int}(\Omega_1)\le T_{\rm clos}(\Omega_1)<T(\Omega_1)
 =4\pi\left(\frac{1}{2\lambda_*}-\frac{1}{\lambda_*^2}
                +\frac{1-\gamma_*}{\lambda_*^3}\right). \tag{9}
\]
Here \(\lambda_*\) is the unique root in \((\pi,19/5)\) of
\[
 \lambda^2-(5+\gamma^2)\lambda+6(1-\gamma)=0,\qquad
 \gamma=\frac{\cos\lambda}{1+\sin\lambda},
\]
and \(\gamma_*=\gamma(\lambda_*)\). This resolves both equalities in dimension three (so their universally quantified versions are false). The proof does not address all higher dimensions.

On \(L^2(0,1)\), let \(A_0\) be the operator with kernel \(1_{\{r+t>1\}}\), and \(A_1\) the operator whose kernel is this indicator times \(P_1(r,t)=(r^2+t^2-1)/(2rt)\). The formula (3) still gives \(2f(1)=\langle A_0v,v\rangle+\langle A_1w,w\rangle\), either by spherical averaging at \(a=1\) directly or by continuity and dominated convergence as \(a\downarrow1\), using \(|P_a|\le1\) on the contributing region. Since \(A_0=RJR\), \(A_0\ge-2/(3\pi)I\). The quantitative lower bound
\[
 A_1\ \ge\ -\sqrt{13/192}\ I \tag{10}
\]
follows from an elementary norm calculation. For fixed \(r\in(0,1)\), write
\[
 4P_1(r,t)^2=\frac{(r^2-1)^2}{r^2t^2}+\frac{t^2}{r^2}
             +\frac{2(r^2-1)}{r^2}.
\]
Integrating first in \(1-r<t<1\), the right side gives \(4r/3-r^2\), and hence \(\|A_1\|_{\rm HS}^2=1/12\). For \(p(r)=2r^2-r\), direct integration gives \(\|p\|_2^2=2/15,\ \langle A_1p,p\rangle=1/60\): the second integral has integrand \((r^2+t^2-1)(2r-1)(2t-1)/2\) on the same triangle. For a check, its monomial integrals are \(1/((i+1)(j+1))-i!j!/(i+j+2)!\). Thus \(p\) has Rayleigh quotient \(1/8\); subtracting \((1/8)\) times the orthogonal rank-one projection onto \(p\) leaves squared Hilbert–Schmidt norm \(1/12-1/64=13/192\). This proves (10). In particular \(I+\lambda A_j\) is strictly positive for both \(j\) throughout \(\pi\le\lambda\le19/5\), since \((19/5)^2(13/192)<1\) and \(19/5<3\pi/2\).

Put \(b(r)=r\) and \(u_\lambda=(I+\lambda A_0)^{-1}b\). The explicit solution is
\[
 u_\lambda(r)=\lambda^{-1}(1-\cos(\lambda r)+\gamma\sin(\lambda r)).
\]
Indeed \(u_\lambda(0)=0\) and \(u_\lambda'(r)=1-\lambda u_\lambda(1-r)\); integration recovers \(u_\lambda+\lambda A_0u_\lambda=b\). The scalar identities
\[
 \begin{split}
 \langle b,u_\lambda\rangle&=\frac1{2\lambda}-\frac1{\lambda^2}
                                  +\frac{1-\gamma}{\lambda^3},\\
 \|u_\lambda\|^2&=\frac{3+\gamma^2}{2\lambda^2}
                                    -\frac{2(1-\gamma)}{\lambda^3},\\
 2\lambda^4\langle A_0u_\lambda,u_\lambda\rangle
    &=\lambda^2-(5+\gamma^2)\lambda+6(1-\gamma)
 \end{split} \tag{11}
\]
follow by integration; in simplifying use \(\gamma\cos\lambda=1-\sin\lambda\), and the last line also uses \(\lambda A_0u_\lambda=b-u_\lambda\). At \(\lambda=\pi\), the last right side is \((\pi-3)^2+3>0\). At \(\lambda=19/5\), \(\sin\lambda<-3/5\): \(x=19/5-\pi\) lies in \((23/35,1)\) by \(3<\pi<22/7\), and \(x-x^3/6>3/5\) on that interval. Thus \(-\gamma>2\); writing \(s=-\gamma\), the right side equals \(36/25+6s-(19/5)s^2<0\) for \(s\ge2\). The continuous quantity \(q(\lambda)=\langle A_0u_\lambda,u_\lambda\rangle\) has a zero, unique because
\[
 q'(\lambda)=-2\left\langle(I+\lambda A_0)^{-1}A_0u_\lambda,A_0u_\lambda\right\rangle<0
\]
(\(A_0\) injective and \(u_\lambda\ne0\)). This justifies the definition of \(\lambda_*\).

Normalize the means as in (5), and let \(u_*=u_{\lambda_*}\). The pair \(v_*=u_*/(3\langle b,u_*\rangle), w_*=0\) is admissible for \(T\), because its value at 1 vanishes. For every admissible pair with this normalization the norm sum is exactly
\[
 \begin{split}
 \|v\|^2+\|w\|^2
 &=\langle(I+\lambda_* A_0)v,v\rangle
       +\langle(I+\lambda_* A_1)w,w\rangle\\
 &=\langle(I+\lambda_* A_0)v_*,v_*\rangle
       +\langle(I+\lambda_* A_0)(v-v_*),v-v_*\rangle
       +\langle(I+\lambda_* A_1)w,w\rangle. \tag{12}
 \end{split}
\]
The first equality uses the exact value constraint at 1, and the cross term in the last equality vanishes by the mean constraint. Both excesses are strictly coercive. This proves the norm minimum and (9)'s value for \(T\) by (2), as \(\|u_*\|^2=\langle b,u_*\rangle\). It also shows any near-extremizing sequence, after these normalizations, has \(v\to v_*\) and \(w\to 0\) in \(L^2\). By (1), Plancherel and \(\||U|^2-|V|^2\|_1\le\|U-V\|_2(\|U\|_2+\|V\|_2)\), these associated \(f\)'s converge in the Fourier algebra norm to the spherical \(f_*\) from \((v_*,0)\).

Finally \(\lambda u_\lambda(1-r)=1-u_\lambda'(r)\) gives
\[
 \lambda^3\langle Ru_\lambda,u_\lambda\rangle
 =\lambda^2\left(\int_0^1u_\lambda-\tfrac12u_\lambda(1)^2\right)
 =\lambda-(1-\gamma)-\tfrac12(1-\gamma)^2.
\]
At \(\lambda_*\) this is negative: \(\gamma\le-1\) on \([\pi,19/5]\), so the total subtraction is at least 4. Therefore \(f_*'(1)\ne0\): with \(w=0\), the right derivative of \(2a f_*(a)\) at \(a=1\) in (3) is \(-\langle Rv_*,v_*\rangle\), and \(f_*(1)=0\). The derivative formula is unweighted here and follows by continuity of the \(L^2\) convolution as before; it agrees with the derivative of the spherical mean from §2. That derivative functional must vanish on every Fourier-algebra limit of admissible interior-supported functions. If the derivative-constrained supremum were \(T\), its near extremizers would by (12) converge in \(A\) to \(f_*\), contradicting this nonzero derivative. This proves the strict gap in (9).
