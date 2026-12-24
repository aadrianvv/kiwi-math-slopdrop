# A strictly convex homogeneous body with exactly two floating configurations

Research manuscript. Independently checked internally; not externally refereed. The question concerns isolated static equilibria, not Ulam's all-orientations question.

**Theorem.** For each dimension \(d\ge3\) there is a finite set \(E_d\subset(0,1)\) such that, for every relative density \(s\in(0,1)\setminus E_d\), there are real-analytic, strictly positively curved homogeneous convex bodies arbitrarily \(C^\infty\)-close to the ball that float statically in exactly two oriented configurations. The reduced orientation potential has one nondegenerate minimum and one nondegenerate maximum. In particular this answers the exact question of R. Beig and B. G. Schmidt in [*Mechanics of floating bodies*, Proc. Roy. Soc. A 477 (2021), 20210595, §5, printed p. 9](https://pure.mpg.de/rest/items/item_3351622_2/component/file_3351624/content#page=9): whether there is a body floating in just two configurations. Here pitch/roll is recorded by the oriented water normal in material coordinates, as in their Theorem 5.1, and not by an additional rotation about the spatial vertical. This is their homogeneous hydrostatic model, without capillarity or steady rotations.

At half density, by contrast, the exact minimum over convex bodies is \(2d\), attained by ellipsoids with distinct semiaxes. We do not settle the other possible exceptional densities in \(E_d\). Beig–Schmidt already give at least two configurations, the even half-density identity (Lemma 5.2), and the triaxial ellipsoid example (§7). Their §5 credits the separate solid-support Arnold question, not the floating one; Ulam's all-orientations problem at half density is also separate. Targeted searches in floating-body work did not find an earlier hydrostatic two-configuration construction.

## 1. Reduced potential and its near-ball derivative

Let \(K\) be a convex body and \(\xi\in S^{d-1}\) the normal into the liquid in body coordinates. Fix \(s\in(0,1)\). There is a unique threshold \(a_K(\xi)\) for which \(A_\xi=K\cap\{x\cdot\xi\ge a_K(\xi)\}\) has volume \(s|K|\). Both strictness of the cap-volume decrease between the two supporting planes and continuity in parameters follow from convexity and nonempty interior, with slicing-plane sets null. Define the translation-invariant, unnormalized orientation potential
\[
V_K(\xi)=\int_{A_\xi}x\cdot\xi\,dx-s\int_K x\cdot\xi\,dx .
\tag{1}
\]
This equals Beig–Schmidt's reduced potential times \(s|K|/g\), after translating to the body's centroid. At the fixed-volume threshold its directional differential in \(v\perp\xi\) is
\[
D_vV_K(\xi)=
 \left(\int_{A_\xi}x\,dx-s\int_K x\,dx\right)\cdot v .
\tag{2}
\]
Thus zero differential means the centers of buoyancy and gravity are on the same vertical, exactly the hydrostatic torque condition after the force-balance volume condition.

For a direct general justification of (2), (1) is the minimum over \(t\in\mathbb R\) of
\[
\int_K(x\cdot\xi-t)_+\,dx+s|K|\,t-s\int_K x\cdot\xi\,dx.       \tag{3}
\]
The derivative in \(t\) is \(s|K|\) minus cap volume, so the minimizer is unique. The expression in (3) is jointly \(C^1\), by dominated convergence off its null slicing plane. The minimizer depends continuously on \(\xi\) by compactness of the permitted heights and uniqueness. Comparing the values at old and new minimizers when \(\xi\) varies gives the usual first-order sandwich, proving differentiability and (2) also for nonsmooth convex bodies.

Deform the unit ball by a radial function \(1+\varepsilon f(\omega)\) with \(f\) smooth on \(S^{d-1}\), and write \(a=a_B\) for the common initial cap height of volume fraction \(s\). Then \(-1<a<1\). Along this deformation the potential is smooth jointly in \((\varepsilon,\xi)\) near \(\varepsilon=0\), with enough uniform angular derivatives to take its first variation in \(C^2(S^{d-1})\). Here is a chart justification. Use a smooth radial diffeomorphism \(F_\varepsilon\) taking the fixed unit ball to the deformed body, equal to the identity close to zero and multiplying radii by \(1+\varepsilon f(\omega)\) close to the sphere; interpolate with a smooth cutoff, whose radial derivative stays positive for small \(\varepsilon\). On the fixed ball the slicing function \(F_\varepsilon(z)\cdot\xi-t\) is a submersion and, at its zero set on the sphere for \(t\) near \(a\), is transverse to the sphere uniformly for small \(\varepsilon\). This holds at the ball because \(|a|<1\), and persists by compactness. Near the cutting plane use this slicing function as one coordinate; at the cutting edge use the boundary defining function of the fixed ball as another coordinate, possible by transversality. After a partition of unity in finitely many such charts, the domain conditions of the integral are fixed coordinate halfspaces and Jacobians and other factors are smooth in the parameters. For (3) its positive part is a fixed coordinate positive part. All needed parameter derivatives pass under the integrals. Thus (3), and also the cap-volume equation, are smooth near the initial configurations. The derivative of cap volume in height at the ball is the negative, nonzero cross-section area. The scalar implicit function theorem and compactness of the normal sphere give the asserted smoothness after choosing the volume threshold.

At the ball, the height derivative in (3) vanishes. Holding \(t=a\) fixed and differentiating the remaining domain integrals in radial coordinates gives
\[
\frac{d}{d\varepsilon}V_{K_\varepsilon}(\xi)\bigg|_{0}
 = \int_{S^{d-1}}\big((\omega\cdot\xi-a)_+ + s a -s\,\omega\cdot\xi\big)
                 f(\omega)\,d\sigma(\omega).                  \tag{4}
\]
Indeed each fixed-domain variation is the surface integrand \(f\) times its displayed weight at radius one. If \(f\) has zero degree-zero and degree-one spherical harmonics, (4) is just the zonal transform \(T_a f\) with kernel \((\omega\cdot\xi-a)_+\).

For degree \(\ell\ge2\) the Funk–Hecke formula gives the scalar eigenvalue
\[
\lambda_\ell(a)
 = c_{d,\ell}\int_a^1 (t-a) C_\ell^{(d-2)/2}(t)
                              (1-t^2)^{(d-3)/2}\,dt,
\quad c_{d,\ell}\ne0.                                         \tag{5}
\]
Its second derivative in \(a\) is the same nonzero multiplier constant times the polynomial \(C_\ell^{(d-2)/2}(a)\) times the strictly positive weight on \((-1,1)\). Therefore \(\lambda_\ell\) has at most \(\ell+2\) distinct zeros there, by two applications of Rolle's theorem. In particular any prescribed finite collection of degrees \(\ell\ge2\) can be inverted simultaneously outside a finite set of heights, hence of densities.

## 2. A two-critical-point potential orthogonal to degree one

Take three of the material coordinates, say \((x,y,z)\). For an odd smooth angle function \(\theta(x)\), rotate the pair \((y,z)\) by \(\theta(x)\), keeping \(x\) and all other coordinates fixed. This is a diffeomorphism of the sphere, with inverse given by the negative rotation using the same \(x\). The resulting height function
\[
F(u)=y\sin\theta(x)+z\cos\theta(x),\qquad u=(x,y,z,\dots),
\tag{6}
\]
is a pullback of the usual height by that diffeomorphism, so has exactly two nondegenerate critical points. Its mean is zero by conditional symmetry at each \(x\). The integrals of \(F\) against \(x\) and all coordinates other than \(y,z\) also vanish. The remaining degree-one tests are proportional to the two weighted averages of \(\sin\theta(x)\) and \(\cos\theta(x)\) with weight \(w(x)=(1-x^2)^{(d-1)/2}\) on \([-1,1]\): the \(x\)-marginal has exponent \((d-3)/2\) and the conditional mean of \(y^2\) or \(z^2\) is \((1-x^2)/(d-1)\). The sine average vanishes by oddness.

To make the cosine average zero with an analytic angle, first let
\[
\theta_0(x)=\pi\frac{\int_0^x w(t)\,dt}{\int_0^1 w(t)\,dt}.
\]
This odd continuous function sends normalized \(w(x)\,dx\) to the uniform law on \([-\pi,\pi]\). The cosine averages of \(b\theta_0\) at \(b=1/2\) and \(b=3/2\) have opposite strict signs, since they are \(\sin(\pi b)/(\pi b)\). Uniformly approximate \(\theta_0\) by an odd polynomial \(p\) (take the odd part of any uniform approximant). The strict signs persist for \(bp\) at those two amplitudes. Varying \(b\) between them gives a polynomial angle \(\theta=bp\) with zero cosine average, and now \(F\) has no degree zero or one.

Approximate (6) in \(C^2\) by a spherical polynomial, for example by Taylor approximations to sine and cosine composed with the bounded polynomial angle. Remove its degree-zero and degree-one harmonics exactly; these projections converge to zero because \(F\) is orthogonal to them. Let \(G\) be a sufficiently close such polynomial. It still has exactly two nondegenerate critical points: the gradient is bounded away from zero away from small coordinate neighborhoods of those of \(F\), and the Hessian keeps its definite sign in sufficiently small such neighborhoods. The extrema of a close uniform approximation lie inside those neighborhoods, and definiteness makes them unique there. Thus \(G\) is a finite sum of harmonics of degrees at least two with the required exact critical behavior.

## 3. Nonlinear construction and the half-density obstruction

Fix this \(G\) in dimension \(d\), and let \(E_d\) be the union of densities corresponding to the finitely many zeros in (5) for its harmonic degrees. For \(s\notin E_d\), choose the spherical polynomial \(f\) by dividing each harmonic component of \(G\) by its multiplier in (5), so that \(T_a f=G\). With radial function \(1+\varepsilon f\) for sufficiently small positive \(\varepsilon\), the body has real-analytic boundary and positive curvature. For instance its one-homogeneous radial gauge is \(C^2\)-close on the sphere to the Euclidean norm, has positive Hessian on tangent directions, has zero radial Hessian by homogeneity, and is globally convex by convexity on lines (on a line through the origin the two one-sided slopes increase). This ensures it is a convex body, and positive principal curvatures follow by the same small \(C^2\) perturbation. As \(\varepsilon\to0\) all derivatives converge to those of the unit ball.

Equation (4) and the \(C^2\) parameter convergence give
\[
\frac{V_{K_\varepsilon} - V_B}{\varepsilon}
              \longrightarrow G \qquad\text{in } C^2(S^{d-1}). \tag{7}
\]
The ball potential \(V_B\) is constant. The same strict-gradient and definite-Hessian neighborhoods used for \(G\) therefore give exactly two critical orientations of \(V_{K_\varepsilon}\). Each has a unique height. In dimension three they are exactly the two static pairs in Beig–Schmidt's notation; positive rescaling or translation of the body does not affect this count. No assertion is made about rotating equilibria.

At \(s=1/2\), the opposite caps are complementary up to a null plane, and subtracting the centroid term in (1) gives \(V_K(-\xi)=V_K(\xi)\), also Beig–Schmidt's Lemma 5.2. By (2) this is a \(C^1\) even function for any convex body. It has at least \(d\) antipodal pairs of critical points by the classical Lusternik–Schnirelmann bound on \(\mathbb{RP}^{d-1}\) (mod-two cup-length \(d-1\)); for this exact \(C^1\) sphere formulation see [Haddad–Jiménez–Villa, Theorem 7](https://link.springer.com/article/10.1007/s12220-026-02570-2#Sec2), whose geometric application there is to section centroids, not floating equilibria. The upper matching example is elementary: for a centered ellipsoid \(A B\), the change of variables \(x=A z\) in (1) gives \(V_{A B}(\xi)=c_{d,s}|\det A|\,|A^\top\xi|\) with \(c_{d,s}>0\) independent of \(\xi\). The unit eigenvectors of \(A A^\top\), with both signs, are exactly its critical directions when all eigenvalues are distinct. This recovers the \(d=3\) ellipsoid count in Beig–Schmidt and gives the sharp obstruction to two configurations at half density in all \(d\ge3\).
