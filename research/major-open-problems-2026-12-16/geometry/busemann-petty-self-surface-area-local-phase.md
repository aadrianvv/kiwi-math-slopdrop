# Ellipsoids are saddles for Busemann self-surface area in dimension three

**Classical scope.** Busemann–Petty's [1956 Problem 7, printed pp. 91–92](https://journals.msp.org/mscand/article/download/2869/2868/2900#page=4) asks for the least Busemann area of a normed unit sphere. Álvarez Paiva–Thompson's [2004 chapter, printed p. 39 after Theorem 6.13](https://library.slmath.org/books/Book50/files/02AT.pdf#page=39) conjectures that for \(d\ge3\) the Euclidean ball's value \(d\kappa_d\) is the minimum, while recording the same value for the rhombic dodecahedron in dimension three. We disprove this conjectured value in dimension three, even for smooth, positively curved zonoids arbitrarily close to the unit ball. We do not identify the true minimum. The [2006 Mustafaev paper, p. 2](https://emis.de/ft/14341#page=2) describes a narrower \(d>3\) conjecture and gives a *different* counterexample in dimension three, about the volume of the polar intersection body, not a strict decrease of self-surface area. The higher-dimensional result here is local only.

**Theorem.** On centrally symmetric \(C^2_+\) bodies, the Euclidean ball, modulo linear equivalence, has precisely one unstable spherical harmonic degree for Busemann self-surface area in dimension \(3\), namely degree \(6\). This is a saddle, not a minimum. In every dimension \(d\ge4\) ellipsoids are strict local minima in the support \(C^2\) topology, with a local \(H^1\)-quadratic lower bound after projecting off the infinitesimal affine modes. The threshold dimension is exact for this local statement.

## 1. The functional and its expansion

Write \(m=d-1\), and denote by \(d\sigma\) the probability surface measure on \(S^m\) and by \(dS_K\) the usual unnormalized surface area measure of \(K\) pushed to its exterior normals. Busemann self-surface area is
\[
 {\cal S}(K)=\kappa_m\int_{S^m}\frac{dS_K(u)}{|K\cap u^\perp|_m}.
\]
Indeed the Busemann area density of an \(m\)-plane in the norm with unit ball \(K\) is \(\kappa_m\) divided by the Euclidean volume of its unit ball \(K\cap u^\perp\). The ratio is invariant under any invertible linear \(T\): both the corresponding section area and tangent area element scale by \(|\det T|\,|T^{-\top}u|\), and the new normal is \(T^{-\top}u/|T^{-\top}u|\). The ball has value \(d\kappa_d\).

Let \(h=1+f\) be the support function of a centrally symmetric body, with \(\epsilon=\|f\|_{C^2}\) small, and let \(\rho\) be its radial function. Set \(B=\nabla_S^2 f+f I_m\). The normalized Funk transform \(R\) is the probability average over each equator. Polar integration in the section and the normal area formula give
\[
 \frac{{\cal S}(K)}{d\kappa_d}
 =\int_{S^m} w\,\det(I_m+B)\,d\sigma,\qquad
 w=(R\rho^m)^{-1}. \tag{1}
\]
Write \(\|f\|_{H^1}^2=\int(f^2+|\nabla f|^2)\,d\sigma\). We prove a remainder uniform for all such \(f\):
\[
 \frac{{\cal S}(K)}{d\kappa_d}
 =1+\tfrac12\|\nabla f\|_2^2-m\int Rf\,(\Delta_S+m)f\,d\sigma
   +m^2\|Rf\|_2^2+O_d(\epsilon\|f\|_{H^1}^2). \tag{2}
\]

**Radial versus support.** Put \(n\) for the normal and \(u\) for the radial direction of the same point \(h(n)n+\nabla f(n)\). If \(a=\nabla f(n)\), then \(\log_n u=a+O(\epsilon |a|)\), and the length of this point is \(1+f(n)+|a|^2/2+O(\epsilon |a|^2)\). Taylor's formula with Hessian bounded by \(\epsilon\) gives \(f(u)=f(n)+|a|^2+O(\epsilon|a|^2)\). After parallel transport, \(\nabla f(u)=a+O(\epsilon |a|)\). The tangent-plane normal relation
\[
 \nabla\rho(u)=-\rho(u)\frac{\operatorname{proj}_{u^\perp}n}{\langle n,u\rangle}
 =\frac{\rho(u)}{1+f(n)}\,a^{\rm pt}
\]
uses exactly the parallel transport \(a^{\rm pt}\) along the short connecting great circle, since \(\tan\angle(n,u)=|a|/(1+f(n))\). Thus
\[
 \rho-1-f=-\tfrac12|\nabla f|^2+O(\epsilon|\nabla f|^2)
 \quad\hbox{pointwise},\qquad
 \|\rho-1-f\|_{H^1}=O_d(\epsilon\|f\|_{H^1}). \tag{3}
\]
Also \(\|\rho-1\|_{C^1}=O_d(\epsilon)\).

Let \(p=mRf\), \(q=R(\frac{m(m-1)}2 f^2-\frac m2|\nabla f|^2)\), and \(s=R(\rho^m-1)\). By (3), \(s=p+q\) up to an \(L^1\) remainder \(O_d(\epsilon\|f\|_{H^1}^2)\), and \(\|s-p\|_{H^1}=O_d(\epsilon\|f\|_{H^1})\). Here the normalized Funk transform preserves spherical integrals, is bounded on \(L^\infty,L^2\), and commutes with rotation derivatives, so is bounded on \(C^1,H^1\) (equivalently use its scalar action on harmonics for the latter). For \(w=(1+s)^{-1}\), consequently,
\[
 \int w=1-\int(p+q)+\int p^2+O_d(\epsilon\|f\|_{H^1}^2),\quad
 \|w-1+p\|_{H^1}=O_d(\epsilon\|f\|_{H^1}).
 \tag{4}
\]
All unmarked integrals are against \(d\sigma\). We also have \(\|w-1\|_{C^1}=O_d(\epsilon)\) and \(\|\nabla w\|_2=O_d(\|f\|_{H^1})\).

**Integrated area determinants.** Let \(\sigma_j(B)\) be elementary symmetric functions and \(T_j(B)\) their Newton tensors, with \(T_0=I\). The spherical tensor \(B\) is Codazzi (its \(fI\) term cancels the unit-curvature commutator), so each \(T_j\) is divergence-free. This follows as well by differentiating the generalized Kronecker determinant expression for \(T_j\) and pairing the symmetric derivative with the alternating indices. Their standard algebra gives \(T_{j-1}:B=j\sigma_j\), \(\operatorname{tr}T_{j-1}=(m-j+1)\sigma_{j-1}\), and \(\|T_j\|_\infty=O_d(\epsilon^j)\). Hence for a scalar multiplier \(W\),
\[
 j\int W\sigma_j=-\int \nabla W\cdot T_{j-1}\nabla f
                   +(m-j+1)\int W f\sigma_{j-1}. \tag{5}
\]
For the last integral when \(j\ge3\), apply the same identity at order \(j-1\) with multiplier \(Wf\). With \(W=w\), all resulting terms are \(O_d(\epsilon\|f\|_{H^1}^2)\): the first term is bounded using \(\|\nabla w\|_2\), and the terms after the second integration have an \(O_d(\epsilon^{j-2})\) tensor times \(w|\nabla f|^2\), \(f\nabla w\cdot\nabla f\), or \(w f^2\). For \(j=2\) use (5) with \(W=w-1\); the remaining \(\sigma_1=(\Delta_S+m)f\) is integrated by parts once, and the same bound follows from \(\|w-1\|_{C^1}=O_d(\epsilon)\). Thus the contribution of weighted determinant degrees \(j\ge2\) is \(\int \sigma_2+O_d(\epsilon\|f\|_{H^1}^2)\). Equation (5) with \(W=1\) gives \(\int \sigma_2=(m-1)\int f(\Delta_S+m)f/2\). Formula (5) can first be used for smooth \(f\); smooth rotational averaging approximates a \(C^2\) support function and preserves the curvature radius lower bound, and the estimates pass in \(C^2\).

For the linear determinant term, (4) and one integration by parts give
\(\int w\sigma_1=\int(1-p)\sigma_1+O_d(\epsilon\|f\|_{H^1}^2)\).
Since \(R\) preserves the mean, \(\int(\sigma_1-p)=0\). Finally \(\int(\sigma_2-q)=\tfrac12\|\nabla f\|_2^2\) by the preceding formula for \(\int\sigma_2\) and the definition of \(q\). Combining all determinant terms with (4) establishes the uniform (2). The relative remainder is essential: a bare \(O(\|f\|_{C^2}^3)\) would not prove strictness in a full neighborhood with unrestricted frequencies.

## 2. Diagonalization and the instability

The eigenvalue of \(-\Delta_S\) on spherical harmonics of degree \(k\) is \(\lambda_k=k(k+m-1)\). On even degrees the normalized Funk eigenvalues are
\[
 r_{2j}=(-1)^j\frac{1\cdot3\cdots(2j-1)}{m(m+2)\cdots(m+2j-2)},\qquad r_0=1 .
\]
For example by Funk–Hecke this is the ratio of the degree-\(2j\) zonal Gegenbauer polynomial at 0 and 1, using parameter \((m-1)/2\), whose elementary coefficients give the displayed products. Thus the coefficient in (2) on a squared \(L^2\) norm of a degree \(k\) harmonic is
\[
 Q_k=\lambda_k/2+\mu_k(\lambda_k-m)+\mu_k^2,\qquad \mu_k=m r_k. \tag{6}
\]
Only even \(k\) occur by central symmetry. As expected \(Q_0=Q_2=0\), the scale and ellipsoid directions. For \(\mu_k\ge0\) and \(k\ge4\), \(Q_k\ge\lambda_k/2\). For the negative even modes other than 2 the largest possible \(|\mu_k|\) is the degree-6 value \(15/((m+2)(m+4))\): the consecutive absolute eigenvalues decrease by the factor \((2j+1)/(m+2j)<1\). If \(m\ge3\), this bound is \(\le3/7\), giving \(Q_k\ge\lambda_k/14\) in every transverse even mode.

For \(m=2,\ k=6\), \(\lambda_6=42,\ \mu_6=-5/8\), so \(Q_6=21-25+25/64=-231/64\). For the remaining negative modes \(k\ge10\), \(|\mu_k|\le63/128<1/2\), so their coefficients are positive by (6). This proves that the only negative degree in dimension three is 6. In particular take \(h(u)=1+tP_6(u_3)\), where \(P_6(z)=(231z^6-315z^4+105z^2-5)/16\) is the usual Legendre polynomial. Then \(h+h''\) in tangent-matrix notation \(I+\nabla_S^2(tP_6)+tP_6 I\) is positive definite for \(|t|\) small, and \(K_t\) has smooth positive curvature. The squared norm of \(P_6(u_3)\) on spherical probability measure is \(1/13\), yielding
\[
 {\cal S}(K_t)/(4\pi)=1-\frac{231}{832}t^2+O(t^3)<1
\]
for all sufficiently small nonzero \(t\). A nonzero fourth harmonic gives a strict increase instead.

These decreasing examples are even zonoids. In dimension three the operator \(F\mapsto\int |u\cdot v|F(v)\,d\sigma(v)\) has constant multiplier \(1/2\) and degree-6 multiplier \(\int_0^1 sP_6(s)\,ds=1/128\). Therefore \(1+tP_6(u_3)\) is the support function of the zonoid generated by the positive even density \(2+128tP_6(v_3)\) for small \(|t|\). Its support realization as a zonoid follows by approximation of the integral of segment supports by finite positive sums.

## 3. Genuine local minima for all \(d\ge4\)

For a support function sufficiently \(C^2\)-close to 1, apply a linear map close to the identity so that the degree-0 and degree-2 parts of the resulting \(f=h-1\) vanish exactly. Indeed the derivative, at the sphere and identity, of the projection of \(h_{(I+A)K}(u)-1\) onto those two degrees, with \(A\) symmetric, is \(A\mapsto u^\top A u\), an isomorphism onto their sum. The usual implicit function theorem (or its finite-dimensional parameter version with \(h\) in a \(C^2\) neighborhood) applies: \(h_{(I+A)K}\) is \(u\mapsto |(I+A)u|\,h((I+A)u/|(I+A)u|)\); this jointly depends \(C^1\) on \((A,h)\) into \(C^0\), and the finite projection uses only that topology. After this change the support is still \(C^2\)-close to 1. The body is not changed as a value of \({\cal S}\).

By (6) the normalized quadratic term of (2) is then \(\ge c_d\|f\|_{H^1}^2\) (the lowest retained degree is 4). Choose the \(C^2\) neighborhood so its \(O_d(\epsilon\|f\|_{H^1}^2)\) error is less than half this term. Equality locally forces the normalized \(f=0\), precisely the ellipsoids. This proves strict local minima without asserting global minimality in \(d\ge4\), or local positivity under merely Hausdorff closeness.

**Prior searches.** The printed 2004 survey explicitly states the ball-value conjecture for \(d\ge3\) and notes equality of the known rhombic dodecahedron example with the ball in \(d=3\); the present sixth-degree perturbation is strictly below both. Mustafaev's scalar bounds and strict polar-intersection counterexample address a different functional, and his narrower \(d>3\) global speculation is not refuted. Targeted searches for this self-area local variation and direct repository terms did not locate the same instability or dimensional local transition.
