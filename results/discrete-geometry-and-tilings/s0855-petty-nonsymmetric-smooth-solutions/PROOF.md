# Smooth nonsymmetric solutions of the polar-projection/difference-body equation

Research proof, 17 December 2026. The polarity estimate and fixed-point construction have been independently checked.

**Theorem.** In every dimension \(d\ge3\), there are \(C^\infty\), positively curved, nonsymmetric convex bodies arbitrarily near the Euclidean ball with
\[
  (\Pi K)^\circ = \frac{K-K}{2\kappa_{d-1}},
  \qquad \kappa_{d-1}=|B^{d-1}_2|.
  \tag{1}
\]
Their difference bodies can be nonellipsoidal. More generally, fix the orthogonal symmetry group \(G\) of a regular \(d\)-simplex centered at zero. Every sufficiently small \(G\)-invariant smooth odd function \(f\) on the sphere can be prescribed as the odd part of the support of a solution \(K\) of (1). Smallness can be taken in any one fixed Sobolev norm \(H^s\), \(s>(d-1)/2+3\). No uniqueness or global parametrization is claimed.

This is the nonsymmetric version of the polar-projection/difference-body characterization stated by [Horváth–Lángi, 2022, Theorem 3 and the paragraph before it](https://link.springer.com/article/10.1007/s10711-022-00673-y#Sec2). The equation is equivalent to their translative constant volume property: \(K\) and \(K+v\) touch exactly for \(v\in\partial(K-K)\); the hull is \(K+[0,v]\) and its volume is \(|K|+h_{\Pi K}(v)\) by parallel slicing. Thus constancy is precisely homothety of \((\Pi K)^\circ\) and \(K-K\). This result does **not** answer or refute the original centrally symmetric Conjecture 2 of [Horváth–Lángi, 2014, §4](https://arxiv.org/pdf/1302.6164#page=8), also equivalent to Petty’s usual symmetric problem. Simplices were already known to satisfy the nonsymmetric equation, and Martini’s characterization says they are the only polytope solutions in \(d\ge3\).

## 1. Projection bodies smooth by a positive Sobolev order

Write \(m=d-1\), \(\Delta=\Delta_{S^m}\) with nonpositive spectrum, and \(B[h]=\nabla_S^2h+hI\). On a sufficiently small \(H^s\)-neighborhood of \(1\), the function \(h\) is positive, \(C^2\), and \(B[h]\) is positive definite, so it is the support of a convex body \(K_h\). Define the normalized brightness support
\[
 p(h)=h_{\Pi K_h}/\kappa_m
   = \mathcal C(\det B[h]),\qquad
 \mathcal C q(u)=\frac{1}{2\kappa_m}\int_{S^m}|u\cdot v|q(v)\,d\sigma(v).
 \tag{2}
\]
The right side is the Cauchy projection formula and the area-measure density. In particular \(\mathcal C1=1\). If \(\mathcal R\) is the normalized equatorial average, then
\[
  (\Delta+m)\mathcal C=m\mathcal R=\mathcal C(\Delta+m).
  \tag{3}
\]
One can see the first equality directly from \((\Delta_u+m)|u\cdot v|=2\delta_{v^\perp\cap S^m}(u)\), since the normal derivative jumps by two and the function solves the homogeneous equation off the equator. The factor is \(|S^{m-1}|/\kappa_m=m\).

The eigenvalue \(r_j\) of \(\mathcal R\) on degree \(j\) is zero for odd \(j\), \(r_0=1\), and
\[
 r_{2k}=(-1)^k\prod_{\ell=1}^k\frac{2\ell-1}{m+2\ell-2}\qquad(k\ge1)
\]
by Funk–Hecke (the zonal Gegenbauer polynomial evaluated at zero divided by its value at one); see [Ivaki, §2](https://arxiv.org/pdf/1610.07331#page=5) for these multipliers. This product is \(O((1+k)^{-(m-1)/2})\) in absolute value, for example by the quotient of gamma functions. As \(\mathcal C\) kills odd degrees, (3) and \(\Delta\)'s eigenvalues give a bounded map \(H^j\to H^{j+2+(m-1)/2}\) for \(\mathcal C\), for every real Sobolev index \(j\). Here \(\Delta+m\) has its only kernel in degree one, so causes no issue. The determinant in (2) is polynomial in \(H^{s-2}\), a Sobolev algebra. Fix \(\alpha=1/2\), which is at most \((m-1)/2\) for \(d\ge3\). Expanding the determinant gives the continuous map \(p:H^s\to H^{s+\alpha}\) near \(1\), with bounded images on small balls, and
\[
 p(1+b+f)=1+m\mathcal R b+Q(b,f),\qquad
 \|Q(b,f)\|_{H^{s+\alpha}}\le C(\|b\|_{H^s}+\|f\|_{H^s})^2
 \tag{4}
\]
when \(f\) is odd. In (4) the linear term comes from \(\operatorname{tr} B[b+f]=(\Delta+m)(b+f)\) and (3). The map commutes with orthogonal symmetries; the image \(p(h)\) is always even.

## 2. Polarity preserves the gain; its first-order estimate at the ball

For a support \(g\) sufficiently near \(1\), let \(P(g)=h_{K_g^\circ}\). We use the Sobolev facts that for \(r-1>m/2+1\), \(H^{r-1}\) is an algebra, its diffeomorphism group on the sphere is a topological group, and composition \(H^{r-1}\) with such diffeomorphisms is continuous and locally bounded (including fractional orders). See [Inci–Kappeler–Topalov, Theorem 1.2 and Appendix B](https://arxiv.org/abs/1107.0488); the usual smooth pointwise composition estimates also apply in this algebra.

For \(g\in H^r\) near \(1\), the inverse Gauss map of \(K_g\) is \(X_g(u)=g(u)u+\nabla_S g(u)\). Its radial direction map \(\alpha_g(u)=X_g(u)/|X_g(u)|\) is an \(H^{r-1}\)-diffeomorphism close to the identity. Let \(u=u_g(w)=\alpha_g^{-1}(w)\) be the original normal at the boundary point in direction \(w\). The polar boundary point of normal \(w\) is \(u/g(u)\): it lies on the polar boundary by support equality and has normal \(w\) because \(X_g(u)\) is a supporting functional there. Consequently
\[
 P(g)(w)=\frac{w\cdot u}{g(u)},\qquad
 \nabla_S P(g)(w)+P(g)(w)w=\frac{u}{g(u)}.
 \tag{5}
\]
The first formula gives regularity \(H^{r-1}\) and the second one recovers the full derivative, so \(P(g)\in H^r\). The same formulas and composition/inversion continuity give continuity in \(H^r\). They also give
\(\|P(1+\eta)-1\|_{H^r}\le C\|\eta\|_{H^r}\) near \(1\): \(\|\alpha_g-\operatorname{id}\|_{H^{r-1}}\le C\|\eta\|_{H^r}\) directly, and \(u-\operatorname{id}=(\operatorname{id}-\alpha_g)\circ u\) gives the identical inverse displacement bound. Formula (5) then bounds function and gradient in \(H^{r-1}\). The regularity assertion \(H^r\to H^r\) also holds when only the \(C^2\)-closeness is small, by the same formulas without uniform high-norm constants.

For the remainder in one fewer derivative, use \(w\cdot u=1-\frac12|u-w|^2\) in (5) and
\[
 \|\eta\circ u-\eta\|_{H^{r-1}}
 \le C\|\eta\|_{H^r}\|u-\operatorname{id}\|_{H^{r-1}} .
 \tag{6}
\]
To obtain (6), insert the normalized straight-line interpolation of \(w\) and \(u(w)\), consisting of diffeomorphisms near the identity in \(H^{r-1}\); integrate the chain rule, using bounded composition on \(H^{r-1}\) and its algebra estimate for the differentiated product. This can first be done for smooth approximations and then by continuity. Expanding the reciprocal of \(1+\eta\circ u\) by the algebra estimate yields
\(\|P(1+\eta)-1+\eta\|_{H^{r-1}}\le C\|\eta\|_{H^r}^2\).
At order \(r\) the preceding linear bound gives \(\|P(1+\eta)-1+\eta\|_{H^r}\le C\|\eta\|_{H^r}\). Interpolating with \(r=s+\alpha\) now gives
\[
  \|P(1+\eta)-1+\eta\|_{H^s}\le C\|\eta\|_{H^{s+\alpha}}^{\,1+\alpha}.
  \tag{7}
\]
This estimate at the ball, rather than a differentiability assertion on an entire \(H^s\) neighborhood, is what is needed below.

## 3. Fixed point with any prescribed invariant odd part

Identify the ambient \(d\)-dimensional space with the sum-zero hyperplane in \(\mathbb R^{d+1}\) and \(G\) with the coordinate permutation group. The only \(G\)-invariant quadratic forms on the hyperplane are multiples of the squared norm (extend invariantly by zero on the constant-vector line, then all diagonal and all off-diagonal entries are respectively equal). Thus there is no nonzero invariant degree-two spherical harmonic. The linear map \(L=I+m\mathcal R\) is boundedly invertible on the closed subspace \(X\subset H^s\) of even \(G\)-invariant functions: its degree-two eigenvalue alone vanishes, its constant eigenvalue is \(d\), and for even degrees \(2k\ge4\) the absolute value of \(m r_{2k}\) is at most \(3/(m+2)<1\). Odd degrees do not occur.

Write \(a=1+b\), \(b\in X\), set \(h=a+f\), and seek the equation \(a=P(p(h))\). By (4) and (7),
\[
 b=L^{-1}\big[-Q(b,f)+P(1+\eta)-1+\eta\big],\qquad
 \eta=p(1+b+f)-1.
 \tag{8}
\]
All terms on the right are even and \(G\)-invariant. For fixed small \(f\) this map is continuous and compact on a sufficiently small closed ball in \(X\): (2) and (5) bound the terms in \(H^{s+\alpha}\), and its inclusion into \(H^s\) is compact. In particular \(L^{-1}\) can either be applied after this compact embedding or as the same bounded diagonal inverse also on \(H^{s+\alpha}\). Take \(\epsilon>0\) small and \(\|f\|_{H^s}\le\epsilon\). On the ball \(\|b\|_{H^s}\le\epsilon\) the right side is bounded by \(C(\epsilon^2+\epsilon^{1+\alpha})\), hence at most \(\epsilon\). Schauder's fixed-point theorem gives a solution. Because \(f\) is smooth, (2), (5) and the equation improve the Sobolev regularity of \(b\) by at least \(\alpha\) at each repetition; in these high orders the radius forms still have the same strict positivity from the initial small ball. Thus \(h\) and the strictly curved body are \(C^\infty\).

The central symmetral \(A=(K_h-K_h)/2\) has support \(a\). As \(p(h)\) is the support of \(\Pi K_h/\kappa_m\), the equation \(a=P(p(h))\) is exactly \(A=\kappa_m(\Pi K_h)^\circ\), giving (1).

## 4. Nonellipsoidal difference bodies

Take \(f=\varepsilon F\), \(F(u)=\sum_{i=1}^{d+1} u_i^3\) on the sum-zero unit sphere, and \(0<|\varepsilon|\) small. This is a nonzero invariant homogeneous cubic spherical harmonic: the Laplacian on the sum-zero hyperplane is a constant multiple of \(\sum_i u_i\) applied to this cubic, hence zero. It is an odd part not representable by a linear function, so \(K\) is not centrally symmetric about any point.

If \(A\) were an ellipsoid, its centered defining quadratic form would be \(G\)-invariant, so \(A\) would be a ball of some radius \(a_0\). Equation (1) would then make \(\Pi K\) a ball too. To see the impossibility directly, if \(h=a_0+\varepsilon F\), the even surface-area density is
\(\frac12[\det(a_0I+\varepsilon B[F])+\det(a_0I-\varepsilon B[F])]\).
For \(u=(1,-1,0,\ldots,0)/\sqrt2\), one has \(F(u)=0\) and \(B[F]_u=0\): tangent vectors satisfy \(w_1=w_2\), so the compression of the ambient Hessian \(6\operatorname{diag}(u)\) vanishes. At \(v=(d,-1,\ldots,-1)/\sqrt{d(d+1)}\), tangent vectors have first coordinate zero, \(F(v)=(d-1)/\sqrt{d(d+1)}\), and the homogeneous spherical Hessian formula gives
\[
 B[F]_v=-\frac{2(d+2)}{\sqrt{d(d+1)}}I .
\]
The density at \(u\) is \(a_0^m\) and is strictly larger at \(v\) by strict convexity of \(x\mapsto x^m\) on positive arguments, since \(m\ge2\) and the two radius matrices are positive. The even cosine transform is injective by the nonzero even multipliers in (3); a constant brightness would force constant density. This contradiction proves that \(A\) and \(K-K\) are nonellipsoidal.

## Priority and relation to the symmetric problem

[Horváth–Lángi, 2022, Theorem 3](https://link.springer.com/article/10.1007/s10711-022-00673-y#Sec2) give the equivalence used here, ask for characterization in the nonsymmetric setting, and credit Martini for the polytope classification. The sharp classical symmetric formulation concerns \(K=-K\) after a translation, not (1) for nonsymmetric \(K\). The recent manuscripts of [S. Chen](https://hexagonmath.org/2611.00401v1) and the parallel polar-projection work concern \(T K\sim K\) or \(T^2K\sim K\) with \(T K=(\Pi K)^\circ\); those equations already force symmetry. Chen’s Corollary 5.1 explicitly assumes central symmetry. The smoothing and harmonic linearization are standard related tools, e.g. in Ivaki’s projection-body iteration work, but the arbitrary prescribed odd-part construction and the nonellipsoidal difference examples are the claims here. Targeted searches for nonsymmetric, smooth or perturbative solutions of \((\Pi K)^\circ\sim K-K\) found the Martini polytope result and statements of the general characterization problem, not an overlapping example or local family. This remains a priority screen, not proof of literature absence.


## 5. A quadratic obstruction without the symmetry restriction

The symmetry hypothesis in the existence statement removes a genuine obstruction. Consider *any* solution of (1) with support close to \(1\) in \(H^s\), and write its support \(1+b+f\) with \(b\) even and \(f\) odd. One can first normalize so that \(\mathcal P_2 b=0\), with \(\mathcal P_2\) denoting orthogonal projection to spherical harmonics of degree two. Indeed (1) is invariant under determinant-one linear changes, because \(\Pi(AK)=(\det A)A^{-\mathsf T}\Pi K\) for such \(A\), as follows by changing variables in the segment-volume identity. For \(A=\exp M\) with \(M\) real symmetric traceless, the derivative at \(M=0\) of the degree-two part of \(h_{A B^d_2}\) is \(u^{\mathsf T} M u\), an isomorphism onto degree two. Finite-dimensional implicit normalization \(M\) near zero is therefore possible for each \(b\) sufficiently small; the dependence on the support in the projected equation is smooth in \(M\), either by change of variables in the projection integrals or directly from \(C^2\)-closeness.

Under this normalization there is a uniform necessary estimate
\[
  \|\mathcal P_2\sigma_2(B[f])\|_{L^2}
       \le C\|f\|_{H^s}^{\,3}.
  \tag{9}
\]
To see this, write \(t=\|f\|_{H^s}\), \(v=\|b\|_{H^s}\). Equations (4), (7) and (8) hold as equations for \(Lb\) before inverting \(L\), without imposing \(G\). Project off degree two and use invertibility on the remaining even space. The improved estimate \(\|\eta\|_{H^{s+1/2}}\le C(v+t^2)\) follows from (4) and the absence of an odd linear term. We obtain
\[
 v\le C\big((v+t)^2+(v+t^2)^{3/2}\big).
\]
For \(v,t\) sufficiently small this implies \(v\le C't^2\) by absorbing the terms \(Cv^2+C'v^{3/2}\). Consequently \(\|\eta\|_{H^{s+1/2}}=O(t^2)\), and the polarity remainder in (7) is \(O(t^3)\). In (4) the quadratic term at \(1\) is \(\mathcal C\sigma_2(B[b+f])\); replacing \(b+f\) by \(f\) costs \(O(t^3)\), and all higher-order terms are \(O(t^3)\). The degree-two projection of \(Lb\) is zero, while \(\mathcal C\) acts by the nonzero multiplier \(1/(m+2)\) on that degree, by (3). This proves (9). In particular if a normalized near-ball family has \(f=\varepsilon F+o(\varepsilon)\) in \(H^s\), its leading direction must satisfy \(\mathcal P_2\sigma_2(B[F])=0\). Conversely, (9) is only stated as a necessary condition, not as a description of a general local moduli space.

For one real spherical harmonic \(F\) of odd degree with \(-\Delta F=\lambda F\),
\[
 \mathcal P_2\sigma_2(B[F])
   =\frac{m+3}{2}(\lambda-m)\,\mathcal P_2(F^2).
 \tag{10}
\]
For verification, let \(Y\) be any degree-two test harmonic, \(-\Delta Y=2(m+1)Y\). The identity for \(\Delta F^2\) gives \(\int Y|\nabla F|^2=(\lambda-m-1)\int YF^2\); the spherical Bochner identity gives \(\int Y|\nabla^2 F|^2=(\lambda-2m)\int Y|\nabla F|^2\). Finally \(2\sigma_2(B[F])=(\operatorname{tr}B[F])^2-\|B[F]\|^2\) has value \((\lambda^2-2(m-1)\lambda+m(m-1))F^2-|\nabla^2F|^2\). Subtracting these coefficients gives (10).

For example, the zonal cubic \(F(u)=u_1^3-3u_1/(d+2)\) cannot be such a first odd direction. With \(Z=u_1\) for a uniformly distributed \(u\) on the sphere, the standard moments \(\mathbb E Z^{2j}=(2j-1)!!/[d(d+2)\cdots(d+2j-2)]\) give
\[
 \frac{\mathbb E[Z^2 F(u)^2]}{\mathbb E[F(u)^2]}=
 \frac{7d+2}{(d+2)(d+6)}>\frac1d \quad(d\ge3).
\]
Thus \(\mathcal P_2(F^2)\ne0\) by testing against \(Z^2-1/d\). In contrast, the invariant cubic of §4 has vanishing degree-two projection of its square by symmetry. For any of the small invariant solutions of §§3–4 the argument also identifies the leading even correction:
\[
 b=-L^{-1}\mathcal C\sigma_2(B[f])+O_{H^s}(\|f\|_{H^s}^3).
\]
