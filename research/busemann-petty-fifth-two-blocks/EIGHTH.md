# The eighth Busemann–Petty problem with orthogonal block symmetry

Research draft. Proposed proof, pending independent review.

## 1. Statement

Let \(K=-K\subset\mathbb R^n\), \(n\ge3\), be a convex body with surface area measure \(S_K\). Write \(\sigma\) for ordinary spherical measure and
\[
               A_K(p)=\operatorname{vol}_{n-1}(K\cap p^\perp),
                          \qquad p\in S^{n-1}.
\]
Consider the equation
\[
                       dS_K=C\,A_K^{\,n+1}\,d\sigma,\qquad C>0.   \tag{1}
\]
This is [Busemann–Petty Problem 8 (1956)](https://doi.org/10.7146/math.scand.a-10457) in the surface-area-measure formulation of [Alfonseca, Nazarov, Ryabogin and Yaskin, pp. 1–3](https://arxiv.org/pdf/2101.08384), who solve it near ellipsoids without block symmetry. In particular (1) requires equality of the measures, not only of their absolutely continuous parts.

**Theorem.** If in some linear coordinates \(K\) is invariant under \(\prod_{\ell=1}^q O(d_\ell)\) on \(\bigoplus_{\ell=1}^q\mathbb R^{d_\ell}\) with \(\sum d_\ell=n\) and **at most two** \(d_\ell<3\), then (1) holds if and only if \(K\) is an ellipsoid.

There is no closeness or regularity assumption. This includes bodies of revolution, and does not address the general problem without the stated symmetries. The method shares the Gaussian lift of the [Problem 5 argument](MANY-BLOCKS.md), but here the rigidity mechanism is an elliptic comparison on a spherical quadrant. We give the argument in full.

For \(T\in GL(n)\), put \(v=T^{-\mathsf T}u/|T^{-\mathsf T}u|\) and \(J=|\det T|\). The section area in direction \(v\) after transformation is \(J|T^{-\mathsf T}u| A_K(u)\). The transformed surface measure is the pushforward of \(J|T^{-\mathsf T}u|\,dS_K(u)\) by the same normal transformation, whose spherical Jacobian is \(J^{-1}|T^{-\mathsf T}u|^{-n}\). Thus (1) is preserved with a changed constant. This proves the converse from the ball and allows free rescaling within blocks.

## 2. Smoothness and notation

The radial function of \(K\) is Lipschitz, being the reciprocal of the positive support function of the polar. Integrating its \((n-1)\)-st power on central equators and comparing by rotations shows \(A_K\) is positive and Lipschitz. Consequently the density in (1) is positive and \(C^{0,\alpha}\) for \(0<\alpha<1\), and has zero first moment by symmetry. By classical Minkowski regularity (Caffarelli; see [Böröczky, Figalli and Ramos, Theorem 9.2.6](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf#page=411)), the boundary and the support function \(h=h_K\) on the sphere are \(C^{2,\alpha}\), and
\[
                   R_h=\nabla_S^2 h+hI>0,\qquad
                     \det R_h=C A_K^{\,n+1}.                     \tag{2}
\]
Here positivity follows from convexity and the positive determinant. These objects are smooth: the boundary gives a \(C^{2,\alpha}\) radial graph by transversality of rays, and differentiating the equator integral by local rotations gives \(A_K\in C^{2,\alpha}\). The uniformly elliptic equation (2) then bootstraps by interior Schauder estimates. More explicitly, rotating (2) and taking difference quotients of its logarithm gives linear equations for the support-function quotients with coefficients the averaged inverse curvature-radius matrices, uniformly elliptic and bounded in \(C^{0,\alpha}\) for small rotations. Local Schauder estimates and passage to the limit give an extra derivative; repeating with the improved coefficients gives smoothness. In passing back to radial coordinates at each step there is no loss: the normal parametrization \(X=h p+\nabla_S h\) and the inverse of \(p\mapsto X/|X|\) have one fewer derivative than \(h\), but the radial gradient is \(\nabla_S\rho(w)=\rho(w)(w-p/(w\cdot p))\) for \(w=X(p)/|X(p)|\), recovering that derivative.

Write
\[
 F(x)=\|x\|_K^2=U(r_1^2,\ldots,r_q^2),\qquad r_\ell=|x_\ell|,
                \qquad D_\ell(r)=U_\ell(r_1^2,\ldots,r_q^2).
\]
Each \(D_\ell\) extends continuously and positively to nonzero tuples, including faces of the orthant. For a positive \(r_\ell\) this follows from the derivative in that block direction divided by \(2r_\ell\), strictly positive by strict convexity and symmetry. At \(r_\ell=0\) take half the second derivative in a block direction there, using evenness and smoothness of \(F\) off zero. This is positive by positive normal curvature, since the direction is tangent to the level surface of \(F\). The functions \(D_\ell\) are homogeneous of degree zero. In each scalar coordinate of a block we therefore have \(\partial F/\partial x_{\ell,a}=2D_\ell x_{\ell,a}\).

If there is just one block the conclusion holds. Otherwise choose a pair \(i,j\) including all indices with \(d_\ell<3\), filling the pair arbitrarily if necessary. By compactness \(D_i/D_j\) has a finite positive maximum over nonzero tuples. Rescale the \(i\)-th block by the square root of this maximum; this divides the ratio at corresponding points by the original maximum. Henceforth
\[
                    D_i\le D_j,\qquad D_i=D_j
                        \ \text{at some nonzero tuple}.           \tag{3}
\]

## 3. The angular sign

For unit \(p\) define
\[
                    Z(p)=\int_{p^\perp} e^{-F(y)}\,dy .
\]
By layer integration this is a dimensional multiple of \(A_K(p)\). Fix a unit first direction in each block. Denote by \(t,s\) the scalar first coordinates of \(p\) in blocks \(i,j\), and by \(y_i,y_j\) the corresponding coordinates of a section point. Let \(\mathcal D=s\partial_t-t\partial_s\) generate rotations between these two coordinate axes. Then
\[
           \mathcal D Z(p)
          =-2\int_{p^\perp} y_i y_j (D_i-D_j)e^{-F(y)}\,dy,       \tag{4}
\]
by rotating the section with its normal. The formula directly gives our sign when \(p\) has only first coordinates in each block and \(t,s>0\), by the following lift.

Enlarge blocks \(i,j\) by two coordinates each, keeping all remaining blocks unchanged. Every enlarged or retained dimension \(d'_\ell\) is now at least three. Denote the length of each lifted block \(v_\ell\) by \(r_\ell\) and its first three coordinates by \(z_\ell\in\mathbb R^3\). For a normal supported on the first coordinates, with components \(p_\ell\), put \(H_p=\{\sum p_\ell z_\ell=0\}\). For any block radial weight \(W(r)\) with absolute convergence,
\[
       -\int_{p^\perp} y_i y_j W(r)\,dy
                        =\frac{ts}{2\pi}\int_{H_p}W(r)\,dv.       \tag{5}
\]
Both use Euclidean section measures and the radii in the respective spaces. For \(W=\exp(-\sum a_\ell r_\ell^2)\), \(a_\ell>0\), let \(S=\sum p_\ell^2/a_\ell\). The original Gaussian section mass is \((\pi S)^{-1/2}\prod(\pi/a_\ell)^{d_\ell/2}\); the conditional covariance of \(y_i,y_j\) there is \(-ts/(2a_i a_j S)\) by subtracting the regression on \(\sum p_\ell y_\ell\). The lifted mass with three independent constraints is \((\pi S)^{-3/2}\prod(\pi/a_\ell)^{d'_\ell/2}\), or \(\pi/(a_i a_j S)\) times the original mass. This proves (5) on Gaussians. Weighting both measures by \(e^{-\sum r_\ell^2}\) and pushing forward by \((e^{-r_\ell^2})_\ell\), the identity at all \(a_\ell\in 1+\mathbb Z_{\ge0}\) identifies all moments of finite signed measures on the compact cube. Polynomial approximation proves (5).

With \(W=(D_i-D_j)e^{-F}\), equations (3)–(5) give \(\mathcal D Z\le0\) at the specified normals. In fact
\[
                     \mathcal D\log A_K\le0\quad(t,s>0) .         \tag{6}
\]
Indeed \(Z\) is a smooth block-invariant function. At any normal with these two block lengths positive, \(\mathcal D Z/(ts)\) depends only on the block lengths: writing the function in the lengths gives the difference of its two block derivatives divided by their respective lengths. One may use the degree-zero homogeneous extension for this calculation. Thus the aligned test suffices for the entire quadrant, with continuity covering any other zero block.

## 4. A maximum principle including the corner

Extend \(h\) homogeneously and let
\[
                 w=\mathcal D h=s X_i-t X_j
\]
where \(X=\nabla h(p)\) is the supporting point, and \(X_i,X_j\) here denote its two scalar first coordinates. At \(X\) one has \(\nabla F(X)=2p/h(p)\), by normality and Euler's identity. Thus
\[
          w=ts\,v,\qquad
          v=\frac{D_i(|X_\ell|)^{-1}-D_j(|X_\ell|)^{-1}}{h(p)}
                                      \ \ge0,                    \tag{7}
\]
where \(D_i,D_j\) are evaluated at the tuple of block lengths. The continuous function \(v\) vanishes somewhere in the **closed** quadrant \(t,s\ge0\), by taking a point on the ray in (3) aligned with nonnegative first directions and its outer normal.

Differentiate the logarithm of (2) by rotations. Since the curvature-radius tensor transforms by the corresponding isometries, its determinant differentiates in support direction \(w\), giving
\[
   \operatorname{tr}\big(R_h^{-1}(\nabla_S^2 w+w I)\big)
                          =(n+1)\mathcal D\log A_K\le0
                    \qquad\text{on }\{t>0,\ s>0\}.
\]
Write \(L=\operatorname{tr}(R_h^{-1}\nabla_S^2)\). As \(w\ge0\) there, \(Lw\le0\). By the strong minimum principle on this connected quadrant, either \(w=0\) there or \(w>0\) throughout. Suppose the latter.

At any point of just one boundary face, \(w=0\), and the Hopf boundary lemma yields a positive inward derivative, so (7) gives \(v>0\) there too. At the intersection of the two faces a uniform argument is needed. Put
\[
        B_{\alpha\beta}=\langle R_h^{-1}\nabla_S\alpha,
                                      \nabla_S\beta\rangle,
           \qquad \alpha,\beta\in\{t,s\},\qquad T=\operatorname{tr}R_h^{-1}.
\]
Near the corner the two diagonal entries are bounded below by a fixed positive number. The mixed entry satisfies \(|B_{ts}|\le C ts\) on the closed quadrant near the corner: it is smooth, and odd under the separate coordinate reflections, by the block symmetries. This bound follows by integrating its mixed derivative in the coordinates \(t,s\) in charts of the form \((t,s,\sqrt{1-t^2-s^2}\,\omega)\), uniformly in the remaining unit direction \(\omega\). Also \(Lt=-Tt,\ Ls=-Ts\).

Set \(b=ts(1+A(t^2+s^2))\). By the product rule
\[
 \begin{split}
 L(ts)&=-2Tts+2B_{ts},\\
 L(t^3s+ts^3)
   &=-4Tts(t^2+s^2)+6ts(B_{tt}+B_{ss})+6(t^2+s^2)B_{ts}.
 \end{split}
\]
Thus \(Lb\ge0\) for fixed sufficiently large \(A\) on \(0<t^2+s^2<\tau^2\) in the quadrant, for sufficiently small fixed \(\tau>0\). On the outer boundary \(t^2+s^2=\tau^2\), \(v\) has a positive lower bound by compactness, interior positivity and the single-face argument. Hence \(w\ge c b\) there for some \(c>0\), and this holds on the two faces by vanishing. The minimum principle for \(w-c b\) on that neighborhood gives \(w\ge c b\) throughout. By continuity \(v\) is positive even at the corner, contradicting its zero in (7).

Therefore \(w=0\) on the quadrant. Equation (7) implies \(D_i=D_j\) on all positive tuples by using their boundary points and aligned normals. Hence \(U\) depends on the corresponding squared variables only through their sum, by integration on segments and continuity. Blocks \(i,j\) merge into one orthogonal block. Inducting on the number of blocks, with (1) preserved by the linear changes and the dimension condition still satisfied, proves the theorem.
