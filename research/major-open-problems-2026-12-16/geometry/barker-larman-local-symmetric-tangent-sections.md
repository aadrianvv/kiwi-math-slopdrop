# Barker–Larman central symmetry of tangent sections: Hausdorff-local ellipsoid rigidity and stability

Research draft, 18 December 2026. Let \(B\) be the Euclidean unit ball, fix \(0<r<1\) and \(d\ge3\).

**Theorem.** There is \(\epsilon_{d,r}>0\) such that the following holds. Let \(L,K\subset\mathbb R^d\) be convex bodies with \(d_H(L,rB)+d_H(K,B)<\epsilon_{d,r}\). If \(K\cap H\) is centrally symmetric for every supporting hyperplane \(H\) of \(L\), then \(K\) is an ellipsoid. Conversely every ellipsoid containing \(L\) in its interior has this property. Neither body is assumed smooth, strictly convex, symmetric, or to share a specified center. This is a double Hausdorff-local theorem at a fixed separated pair; the radius of its neighborhood may depend on \(r\). It does not assert global Barker–Larman or uniformity at \(r=0,1\).

In fact the proof gives a local quantitative estimate. Let \(T\) send the centroid of \(K\) to \(0\) and make the covariance of the uniform law on \(TK\) equal to \(I/(d+2)\), using the positive definite linear part. Write \(\rho_{TK}\) for the radial function from \(0\), \(t(u)=h_{TL}(u)\), and \(S_u=(TK\cap\{x:u\cdot x=t(u)\})-t(u)u\). Then with normalized spherical measure,
\[
\|\rho_{TK}^{-2}-1\|_{L^2(S^{d-1})}
\le C_{d,r}\left(\int_{S^{d-1}}\inf_{a\in u^\perp} d_H(S_u,2a-S_u)^2\,du\right)^{1/2}.
\tag{1}
\]
The corresponding original-coordinate section defects are equivalent up to bounded factors: \(T\) has uniformly bounded singular values above and below, and its smooth map on hyperplane normals has Jacobian bounded above and below. The normalization makes \(T^{-1}B\) a particular comparison ellipsoid, not an assertion of an optimizer for some distance.

**Exact question and prior.** The arbitrary-inner-body ellipsoid implication already occurs as [Barker's 1997 UCL thesis, Conjecture 2.1.1, printed p. 37](https://discovery.ucl.ac.uk/id/eprint/10102000/1/Convex_tomography_and_the_char.pdf#page=38); the immediately following partial theorem imposes, among other things, strict convexity and central symmetry of the outer body and a small, smooth, differently centered inner body. [Larman, April 2001 Oberwolfach report p. 11](https://publications.mfo.de/bitstream/handle/mfo/2655/Report_01_18.pdf?isAllowed=y&sequence=1#page=11) explicitly poses the arbitrary-inner-body ellipsoid conclusion in dimension three; see also [Barker–Larman (2001), Conjecture 1, p. 81](https://doi.org/10.1016/S0012-365X(01)00111-X) and the exact restatement in [Zawalski (2026), Conj. 2.3](https://arxiv.org/html/2603.29130v1#S2.SS2). [Makai–Martini, pp. 2, 7](https://www.renyi.hu/~makai/barlar.pdf#page=2) explicitly distinguish this from the sectional-volume question and state their method does not yield its local solution. Their specific near-contact expansion is not asserted here. The inner-ball ellipsoid branch is also [Ryabogin–Yaskin–Zvavitch, Question 18](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=9); its additional origin-symmetry question is already trivially negative, since any sufficiently small nonzero translate of \(B\) still contains \(rB\) and all its sections are disks.

The common-centered symmetric subcase is old: [Montejano–Morales-Amaya, Shaken False Centre Theorem I (2007)](https://www.cambridge.org/core/journals/mathematika/article/abs/shaken-false-centre-theorem-i/AE393EB5100925F0D11DBB72CB4BA5B6) handles the even, strictly positive offset function in dimension three. This yields the higher-dimensional common-centered subcase by projecting both bodies to each three-space \(V\): for \(u\in V\), section and orthogonal projection commute because the scalar product with \(u\) is conserved, and ellipsoidal three-dimensional projections make the outer support squared quadratic by the parallelogram identity. Their assumption of outer symmetry is not used below. [Montejano (2004), Thm. 1.2](https://www.mathnet.ru/eng/tm16) assumes a 2-cycle, in particular an odd offset function, not a family of supporting planes with strictly positive offsets. [Morales-Amaya, arXiv:2307.07624v3, Thm. 1](https://arxiv.org/html/2307.07624v3) assumes a centrally symmetric strictly convex outer body, a suitable inner ball not containing its center; [Morales-Amaya–Mondragón–Jerónimo-Castro, arXiv:2401.03983v2, Thm. 4](https://arxiv.org/pdf/2401.03983v2#page=5) imposes ellipsoidal sections and additional hypotheses. Neither supplies the separated pair above. Scalar equal-volume results, positive or negative, concern a different conjecture. The paired-latitude norm-stability argument below is the same analytic mechanism as in our companion Bianchi–Gruber one-sphere result, with a different geometric linearization.

## 1. Normalization and control without differentiability of the bodies

Let \(C=TK\), \(M=TL\). If \(b\) and \(\Sigma\) are the centroid and covariance of \(K\), then \(T(x)=((d+2)\Sigma)^{-1/2}(x-b)\). The inclusions \((1-\epsilon)B\subset K\subset(1+\epsilon)B\) show by bounded integrands and small annular volume that \(b\to0\) and \(\Sigma\to I/(d+2)\) as \(d_H(K,B)\to0\). Thus \(C\to B\) and \(M\to rB\) in Hausdorff distance uniformly in this neighborhood. Invertible affine maps preserve supporting planes and section central symmetry. For small enough \(\epsilon\), all sections under consideration meet the interior, as does \(M\) itself.

Write \(F(x)=\|x\|_C^2\) for the square of the Minkowski gauge of \(C\) about \(0\); here the gauge need not be symmetric. It is convex, nonnegative and positively homogeneous of degree two. Put \(G(x)=F(x)-|x|^2\), \(f=G|_{S^{d-1}}=\rho_C^{-2}-1\), \(\delta=\|f\|_\infty\). Thus \(G(x)=|x|^2 f(x/|x|)\) for \(x\ne0\) and \(|G(x)|\le C\delta\) on a fixed larger ball. On any fixed smaller ball,
\[
\operatorname{Lip}G\le C\sqrt\delta .
\tag{2}
\]
Indeed any subgradient \(q\) of \(F\) at \(x\) satisfies, for unit \(e\) and small \(s>0\), \(|(q-2x)\cdot e|\le s+C\delta/s\) by applying the two subgradient inequalities at \(x\pm se\). Take \(s=\sqrt\delta\) (the case \(\delta=0\) is immediate); integrate along line segments, since finite convex functions are locally Lipschitz. Similarly \(h_M(x)-r|x|\) is uniformly \(O(d_H(M,rB))\) on a larger annulus. Apply the same subgradient argument against \(r|x|\), whose Hessian is bounded on an annulus around the sphere, and integrate along great-circle arcs to obtain
\[
\|t-r\|_\infty+\operatorname{Lip}_{S^{d-1}}(t-r)=o(1),
\qquad t=h_M|_{S^{d-1}} .
\tag{3}
\]
Equivalently, a support point at \(u\) lies within \(O(\sqrt{d_H(M,rB)})\) of \(ru\), by bounding its length and its scalar product with \(u\). No smoothness of \(M\) is required.

Let \(P_{\le2}\) denote the projection in spherical \(L^2\) onto harmonic degrees \(0,1,2\). The centroid and covariance identities in polar coordinates, with \(\rho=\rho_C\), are
\[
\int w\rho(w)^{d+1}\,dw=0,\qquad
d\int ww^T\rho(w)^{d+2}\,dw=I\int\rho(w)^d\,dw.
\]
Taking trace in the second identity gives \(\int(\rho^{d+2}-\rho^d)=0\); its traceless part gives \(\int(ww^T-I/d)\rho^{d+2}=0\). Use \(\rho=(1+f)^{-1/2}\) and Taylor-expand each factor with uniform remainder \(O(f^2)\). On the constant term, \(\rho^{d+2}-\rho^d=-f+O(f^2)\). Each linear or traceless quadratic coefficient has a nonzero linear multiplier. Since these test polynomials span the degrees in question and \(\int f^2\le\delta\|f\|_2\), this yields
\[
\|P_{\le2}f\|_2\le C_d\delta\|f\|_2.
\tag{4}
\]

## 2. Exact translation of the sectional symmetry condition

Use the fixed Stiefel bundle of pairs \(u,v\in S^{d-1}\) with \(u\perp v\), with measure \(\mu\) given by uniform \(u\), then uniform \(v\) in \(u^\perp\). For brevity \(t=t(u)\), \(a_0=(1-t^2)^{1/2}\), and \(s=s(u,v)\) is the radial function of \(S_u\) about \(0\). Uniform inner and outer balls for \(C\) give, in \(u^\perp\), balls of radii \(a_0\pm C\delta\) containing/bounded by \(S_u\). In particular \(a_0,s\) have fixed positive lower bounds and \(s\) is uniformly Lipschitz in \(v\) (the radial function is the reciprocal of the section gauge on the unit sphere, and the gauge is uniformly Lipschitz by subadditivity and the inner ball). At \(x=t u+s v\), \(F(x)=1\). With \(w_+(u,v)=tu+a_0v\) we have
\[
(s-a_0)(s+a_0)=-G(x),\qquad
s-a_0=-\frac{f(w_+)}{2a_0}+O(\sqrt\delta\,|f(w_+)|).
\tag{5}
\]
For the second equation, first use (2) and \(|x-w_+|=|s-a_0|\) in the first to absorb \(C\sqrt\delta|s-a_0|\) and get \(|s-a_0|\le C|f(w_+)|\). Substitute this into the first equation after subtracting \(-f(w_+)/(2a_0)\). The quotient in (5) also gives \(\operatorname{Lip}_v(s-a_0)\le C\sqrt\delta\), since its numerator is \(O(\sqrt\delta)\)-Lipschitz by (2) and uniformly \(O(\delta)\), and its denominator is uniformly positive and Lipschitz. These estimates are along fixed \(u\)-fibers.

Write \(m=d-1\), let \(c(u)=m\int v\,h_{S_u}(v)\,dv\) in that fiber, and \(e(u)=d_H(S_u,2c(u)-S_u)\). Thus \(|c(u)|\le C\delta\) from the ball comparison, and \(e(u)\le (m+1)\inf_{b\in u^\perp}d_H(S_u,2b-S_u)\). In fact \(\int vv^Tdv=I_{u^\perp}/m\), so
\[
c-b=\tfrac m2\int v\,[h_{S_u}(v)-h_{S_u}(-v)-2b\cdot v]\,dv;
\]
the bracket sup norm is the defect at \(b\). The functions are measurable, indeed continuous in local bundle charts: the section radial function is the unique positive boundary root along a ray from a uniformly interior basepoint, and \(F\) and the parameters are continuous. If the section is centrally symmetric, \(e=0\) and \(c\) is its center in the shifted coordinates.

For the section reflection, let \(y=2c-s(u,v)v\) and \(v'=y/|y|\). This is a boundary point of \(2c-S_u\), which contains a fixed inner ball about \(0\). The radial functions of \(S_u\) and its reflection differ uniformly by \(O(e(u))\): mutual Hausdorff inclusions and that inner ball give the mutual dilations \(1+O(e(u))\). Hence
\[
s(u,v')=|y|+O(e(u))
=s(u,v)-2c\cdot v+O(|c|^2+e(u)).
\]
As \(v'=-v+O(|c|)\), the improved Lipschitz bound following (5) replaces \(s(u,v')\) by \(s(u,-v)\) with error \(O(\sqrt\delta\,|c|)\). It follows that
\[
s(u,v)-s(u,-v)=2c(u)\cdot v+O(\sqrt\delta\,|c(u)|+e(u)).
\tag{6}
\]
This is the exact first-order reflection derivative; no derivative of \(K\) is used.

Set \(w_-(u,v)=tu-a_0v\), \(D_t f=f(w_+)-f(w_-)\), and \(P\) the fiberwise orthogonal projection onto linear functions \(v\mapsto v\cdot z\), \(z\in u^\perp\). Put \(\mathcal L_t=(I-P)D_t\). The two pullbacks \(f\mapsto f(w_\pm)\) are uniformly \(L^2\)-bounded by the change of variables in §3 below. Subtracting (5) at \(\pm v\) and multiplying by \(2a_0\), equation (6) gives
\[
\|c\|_{2}\le C(\|f\|_2+\|e\|_2),\qquad
\|\mathcal L_t f\|_{2}\le C(\sqrt\delta\,\|f\|_2+\|e\|_2).
\tag{7}
\]
Indeed the main center term is \(4a_0\,c\cdot v\), with fiber norm \(4a_0|c|/\sqrt m\). The errors from (5) have \(L^2\) norm \(O(\sqrt\delta\,\|f\|_2)\); the center error \(O(\sqrt\delta\,\|c\|_2)\) can be absorbed to give the first estimate. Projecting away that main center term gives the second.

## 3. Uniform lower bound for the paired-latitude diagnostic

First suppose \(t\) is smooth with \(\|t-r\|_{C^1}\) small. The map \((u,v)\mapsto(u,w_+(u,v))\) is a smooth parametrization of the incidence \(u\cdot w=t(u)\); its inverse is \(v=(w-t(u)u)/\sqrt{1-t(u)^2}\). The same incidence has reverse parametrization by \((w,\xi)\) with \(w\perp \xi\), \(|w|=|\xi|=1\):
\[
u=bw+\sqrt{1-b^2}\,\xi,\qquad b=t(bw+\sqrt{1-b^2}\,\xi).
\tag{8}
\]
Indeed \(b\) must be in a fixed small interval about \(r\), where the derivative in \(b\) of \(b-t(bw+\sqrt{1-b^2}\xi)\) is \(1+O(\|t-r\|_{C^1})\) and the endpoint signs are opposite. Formula (8) is smoothly invertible and its coordinate map is uniformly \(C^1\)-close to its \(t\equiv r\) counterpart by implicit differentiation. Thus the measure \(\mu\) in the \((w,\xi)\) variables has smooth bounded density converging uniformly to \(1\), relative to uniform \(w\), then uniform \(\xi\). This proves the pullback bounds. The density at \(r\) is \(1\) by rotation invariance and normalization.

We show \(Q_t=\mathcal L_t^*\mathcal L_t\to Q_r\) in operator norm as \(\|t-r\|_{C^1}\to0\). For \(D_t^*D_t\), the two diagonal terms in the square are identical multiplication terms, converging to \(I\) each by (8). The cross term is given by a bounded self-adjoint operator \(A_t\) whose positive kernel pairs \(w=w_+(u,v)\) and \(w_-(u,v)=2t(u)u-w\); the measure is symmetric by \(v\mapsto-v\). It has bounded row and column masses by (8). In reverse coordinates its conditional output point is \(2t(u)u-w\), with \(u\) as in (8). At constant \(r\) this is \((2r^2-1)w+2r\sqrt{1-r^2}\,\xi\), a fixed nondegenerate latitude. The kernel formulas give \(A_t\to A_r\) strongly by uniform convergence on continuous test functions and the uniform norm bound.

For norm convergence, compose this transition twice. At \(r\), denote the resulting chain by \(w,w_1,w_2\); consecutive correlations are \(2r^2-1\in(-1,1)\). More generally for any two fixed correlations \(\alpha,\beta\in(-1,1)\), the map from the two transverse latitude variables to \(w_2\) is a submersion except when \(w_2\in\operatorname{span}(w,w_1)\). The second variation supplies \(w_2^\perp\cap w_1^\perp\); varying \(w_1\) in \(w^\perp\cap w_1^\perp\) supplies the missing component by differentiation of \(w_1\cdot w_2=\beta\), unless the projection of \(w_2\) onto the space of that variation vanishes. The exceptional set is two points on the second transverse sphere. Cut off neighborhoods of angular radius \(\eta>0\) of these points with a smooth cutoff. For \(t\) near \(r\), identify the second fiber by the shortest rotation taking its unperturbed axis to its perturbed axis. All conditional weights remain uniformly bounded. The discarded positive kernel has row mass \(O(\eta^{d-2})\) and column mass \(O(1)\), the latter from domination by the full symmetric positive kernel. The Schur estimate gives discarded operator norm \(O(\eta^{(d-2)/2})\).

On the retained set the submersion is uniform. For clarity, its pushforward kernels converge uniformly even when only \(C^1\) closeness, not higher-derivative control of \(t\), is available. Use finitely many local product charts and compactly supported smooth partition weights on the retained domain. In each chart choose \(d-1\) fiber coordinates whose derivative onto the output coordinates is invertible at the base; retain all other variables, including the starting direction, as parameters. On smaller product boxes, the selected change of coordinates is uniformly injective with inverse and inverse Jacobian uniformly close to the base's. This follows by keeping its derivative uniformly close to a fixed invertible matrix on each coordinate box, and the inverse function theorem. After the change of variables, the density is obtained by integrating the cutoff times the inverse Jacobian and the original weights over the remaining coordinates. Compact support in the chart gives uniform convergence also across moving chart images, by extending the density contribution by zero there. The weights and Jacobians converge in \(C^0\) because the maps converge in \(C^1\). This proves the pushforward claim. Letting \(\eta\downarrow0\) gives \(A_t^2\to A_r^2\) in norm, and the retained continuous kernels at \(r\) also show \(A_r^2\) compact. For any finite-rank orthogonal projection \(J\), self-adjointness gives \(\|A_t(I-J)\|^2=\|(I-J)A_t^2(I-J)\|\). Choose \(J\) with small compact tail at \(r\), use convergence of the squares, and use strong convergence on the finite-dimensional range of \(J\). This proves \(A_t\to A_r\) in norm and compactness of \(A_r\).

The subtracted term \(D_t^*P D_t\) is also norm-continuous and compact at \(r\). The fiber projection has kernel \(m v\cdot v'\). Changing the signs of \(v,v'\) in the four terms of its bilinear form writes it as a smooth bounded signed weight (\(4m v\cdot v'\)) on pairs \(w_+(u,v),w_+(u,v')\). Its absolute measure is dominated by a constant times the symmetric positive pair measure with independent \(v,v'\) in one fiber at \(u\). Given the first direction \(w\), this goes from \(w\) to \(u\) by (8), then to \(w_+(u,v')\); the two correlations at \(r\) are \(r,r\). The same rank, cutoff, and Schur argument applies directly to this two-step map. The signed discarded part is dominated by the corresponding positive kernel with bounded column mass. This proves the claim on \(Q_t\); in particular \(Q_r=2I+\) compact.

At constant \(t=r\), rotational equivariance makes \(Q_r\) scalar on each harmonic degree. Degrees \(0,1,2\) are killed by \(\mathcal L_r\), since their paired differences are linear or zero on each fiber. On any higher odd degree \(\ell\), take the restriction of a nonzero homogeneous harmonic polynomial \(H_\ell(x_1,\ldots,x_{d-1})\), and test at \(u=e_d\). The difference is \(2(1-r^2)^{\ell/2}H_\ell(v)\), not removed by \(P\). On even \(\ell\ge4\), instead take \(x_d H_{\ell-1}(x_1,\ldots,x_{d-1})\), which is also harmonic, obtaining \(2r(1-r^2)^{(\ell-1)/2}H_{\ell-1}(v)\). Such transverse harmonics exist because \(d-1\ge2\). The witness is continuous in the observer and nonzero in \(L^2\) in a neighborhood, so every degree \(\ell\ge3\) has a positive eigenvalue. Since \(Q_r=2I+\) compact, their infimum is positive. Operator-norm convergence gives a uniform estimate, with \(c_{d,r}>0\),
\[
\|\mathcal L_t g\|_2\ge c_{d,r}\|g\|_2
\quad \text{when }P_{\le2}g=0,\quad \|t-r\|_{C^1}\text{ small}.
\tag{9}
\]

Finally (9) and the uniform upper pullback bound also hold on continuous test functions for nonsmooth \(t\) with \(\|t-r\|_\infty+\operatorname{Lip}(t-r)\) sufficiently small. Smooth \(t\) by averaging against a nonnegative smooth identity-approximating density on the rotation group; the sup norm and spherical Lipschitz seminorm of \(t-r\) do not increase and the convergence is uniform. Pass to the limit on continuous test functions, for which all the associated evaluation pullbacks converge uniformly, and \(P\) is fixed. This is the only extension to nonsmooth offsets needed here.

## 4. Conclusion

Using (4), (9), the uniform upper bound, and the reverse triangle inequality gives
\[
\|\mathcal L_t f\|_2\ge
c_{d,r}\|(I-P_{\le2})f\|_2-C_{d,r}\|P_{\le2}f\|_2
\ge (c_{d,r}-C'_{d,r}\delta)\|f\|_2 .
\]
The offset smallness follows from (3). Absorb the \(O(\sqrt\delta)\|f\|_2\) term in (7) to obtain \(\|f\|_2\le C\|e\|_2\), and use the center-defect comparison in §2 for (1). For exact symmetry \(e=0\), hence \(f=0\) everywhere by continuity. This means \(C=B\) and the original body is \(T^{-1}B\). All hyperplane sections of an ellipsoid that meet its interior are ellipsoids in their respective hyperplanes, proving the converse.