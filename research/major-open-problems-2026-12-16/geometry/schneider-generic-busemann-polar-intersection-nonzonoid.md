# Schneider’s generic Busemann-area conjecture: every symmetric polytope is obstructed

**Theorem.** For every \(n\ge3\) and every full-dimensional origin-symmetric polytope \(P\subset\mathbb R^n\), the polar \((IP)^\circ\) of its intersection body is not a zonoid. Consequently the origin-symmetric convex bodies \(K\) for which \(IK\) is not the polar of a zonoid form a dense open set in the Hausdorff topology. The corresponding class is also dense open in the Banach–Mazur compactum. In \(n=2\) the conclusion is false, since every origin-symmetric planar convex body is a zonoid (and likewise the one-dimensional interval case is trivial).

This answers Rolf Schneider’s conjecture from [*On the Busemann Area in Minkowski Spaces*, 2001, p. 264](https://ftp.gwdg.de/pub/misc/EMIS/journals/BAG/vol.42/no.1/b42h1rsc.pdf#page=2) in its standing dimension \(n\ge3\), and [AIM *Fourier analytic methods in convex geometry*, Problem 10, p. 3](https://aimath.org/WWN/fourierconvex/fourierconvex.pdf#page=3). Schneider’s Lemma 1 identifies positive Crofton representability of the codimension-one Busemann area with the zonoid property of \((IK)^\circ\). His Theorems 1–2 give neighborhoods/results near the Euclidean ball or the cube, not density for arbitrary bodies. In particular the derivative formula in his §3, equation (8), already supplies the local face mechanism we use; the new step is recovering and summing the required generating masses on *all* ridge equators, and the John/trace obstruction to their total mass. Schneider’s earlier cube and cross-polytope examples are also prior. [Alfonseca, arXiv:1303.3813](https://arxiv.org/abs/1303.3813) concerns special conditions for bodies of revolution in dimensions four and six, not the density assertion. The [UnsolvedMath index entry AIM-CONVEX_GEOMETRY-0038](https://www.unsolvedmath.com/problems?category=6&set=14) lists a partial closedness/dimension/certificate treatment by title; the indexed record does not claim an all-polytopal obstruction or density. Targeted searches did not locate an exact preceding proof.

## 1. The total generating mass forced by ridges

Write \(m=n-1\), let \(S=S^{n-1}\), write \(\omega_j=|S^j|\), and let \(\sigma\) denote normalized surface measure on \(S\). On \(S\), set
\[
 f=\rho_P^m,\qquad F(u)=\frac1{\omega_{n-2}}\int_{S\cap u^\perp} f(w)\,d\mathcal H^{n-2}(w),\qquad h(u)=F(u)^{-1}.
\]
Polar integration in \(u^\perp\) gives \(\rho_{IP}(u)=\kappa_{n-1}F(u)\) with \(\kappa_{n-1}=\omega_{n-2}/m\), so by [Busemann’s convexity theorem (1949)](https://pmc.ncbi.nlm.nih.gov/articles/PMC1062952/) the homogeneous extension of \(h\) is the support function of \(L=\kappa_{n-1}(IP)^\circ\). Also \(\int_S F\,d\sigma=\int_S f\,d\sigma\) by rotation invariance.

The radial images on \(S\) of the relative interiors of the facets of \(P\) are the open smooth pieces of \(f\). If a facet is in the supporting plane \(\langle x,v\rangle=b>0\), \(|v|=1\), then \(f(w)=b^m\langle w,v\rangle^{-m}\) on its piece. Globally \(f\) is the reciprocal \(m\)-th power of the maximum of the facet functionals \(\langle w,v\rangle/b\), hence is Lipschitz. For each ridge \(E\) (a face of dimension \(n-2\)), let \(G_E\) be the radial image of its relative interior. Its linear span \(W_E\) has dimension \(n-1\), as the affine hull of \(E\) avoids zero. On \(G_E\), \(f\) has a downward normal derivative jump of size \(J_E(w)\ge0\), the left derivative minus the right derivative along a unit normal to \(W_E\). Reversing the choice of normal does not change this size. This follows directly by taking the minimum of the two smooth radial-power sheets there; other facets are inactive at the relative interior. Away from the ridges and lower-dimensional boundaries, \(f\) is smooth.

For each distinct ridge hyperplane \(W=u^\perp\), let \(J_W=\sum_{E:W_E=W}J_E\mathbf 1_{G_E}\) on \(S\cap W\). We claim the tangent one-sided directional derivative sum is
\[
 D_v^+h(u)+D_{-v}^+h(u)
  =\frac{h(u)^2}{\omega_{n-2}}\int_{S\cap W}|\langle v,w\rangle| J_W(w)\,d\mathcal H^{n-2}(w),
 \qquad v\in W.
\tag{1}
\]
For clarity take the rotation with infinitesimal skew map \(v u^\mathsf T-u v^\mathsf T\), so \(u\) moves in direction \(v\) and equator points \(w\) move in direction \(-\langle v,w\rangle u\). Differentiate under the equator integral using Lipschitz domination. The two derivatives of a smooth piece cancel; their sum at a ridge in \(W\) equals \(-|\langle v,w\rangle|J_W(w)\). Other ridge hyperplanes intersect this equator in a set of zero \((n-2)\)-measure, and the radial images of faces of dimension at most \(n-3\) are also null there. Differentiating the reciprocal \(1/F\) yields (1). The rotation curve and the tangent straight-line perturbation give the same derivatives since their unit sphere directions agree to first order and \(h\) is Lipschitz; the homogeneous extension has no extra first-order factor in tangent directions.

Suppose \(L\) were a zonoid. Its normalized convention here is \(h(u)=\int_S|\langle u,w\rangle|\,d\mu(w)\) for an even finite positive generating measure \(\mu\). From this formula directly,
\[
 D_v^+h(u)+D_{-v}^+h(u)
      =2\int_{S\cap W}|\langle v,w\rangle|\,d\mu(w).
\]
The derivatives away from the equator cancel and on it the absolute value contributes \(2|\langle v,w\rangle|\). Comparing with (1), injectivity of the cosine transform on even finite measures on \(S\cap W\) gives
\[
 \mu|_{S\cap W}
     =\frac{h(u)^2}{2\omega_{n-2}} J_W\,\mathcal H^{n-2}|_{S\cap W}.
\tag{2}
\]
Here \(J_W\) is even since \(P\) is symmetric; the measure on the right is therefore even as is the measure on the left. We use the standard uniqueness in the zonoid generating-measure theorem in dimension \(n-1\ge2\) (e.g. [Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, §3.5](https://djvu.online/file/1bwpaWGe418FE)). In particular the restrictions in (2) give zero mass to pairwise intersections of distinct equators, so their masses can all be summed without double counting. Averaging the cosine representation on \(S\), with
\[
 c_n=\int_S|\langle u,e_1\rangle|\,d\sigma(u)=\frac{2\omega_{n-2}}{m\omega_{n-1}},
\]
yields the necessary bound
\[
 \int_S h\,d\sigma
 \ \ge\ \frac1{m\omega_{n-1}}\sum_E h(u_E)^2\int_{G_E} J_E\,d\mathcal H^{n-2},
 \qquad u_E\text{ a unit normal to }W_E .
\tag{3}
\]

The Laplace–Beltrami distribution of the continuous piecewise smooth \(f\) is its regular Laplacian on the open facet pieces, minus the ridge density \(J_E\,\mathcal H^{n-2}|_{G_E}\) summed over the ridges. Integrate by parts on the finitely many spherical facet cells: continuity cancels the zeroth-order interface term, the outward-normal derivatives give precisely the jump term, and the lower-dimensional faces contribute no boundary surface measure. Its integral on the sphere is zero. Thus \(\omega_{n-1}^{-1}\sum_E\int J_E=\int_S\Delta_{\rm reg} f\,d\sigma\). On a facet cell let \(s=\langle w,v\rangle>0\) and use \(|\nabla_S s|^2=1-s^2,\ \Delta_S s=-ms\). The sheet formula above gives exactly
\[
 \Delta_{\rm reg} f
  =m^2 f+m(m+1) f\,|\nabla_S\log\rho_P|^2 .
\tag{4}
\]

## 2. John position and the contradiction

We may put \(L\) in symmetric John position, so its largest inscribed ellipsoid is the unit ball. Indeed \(I(AP)=|\det A|A^{-T}IP\), by the Jacobian of \(A\) on the relevant central hyperplanes. Consequently \(L(AP)=|\det A|^{-1}A L(P)\), and any desired linear change of \(L\) can be realized by \(A\) followed by the appropriate positive scalar in this identity. The zonoid property is affine invariant. Here \(h\ge1\), and there exist John contact unit vectors \(v_i\) and positive coefficients \(b_i\) with \(h(v_i)=1\) and \(\sum_i b_i v_i v_i^\mathsf T=\mathrm{Id}\). Thus \(x=\sum_i b_i\langle x,v_i\rangle v_i\) and \(\sum_i b_i=n\), so subadditivity and symmetry of \(h\) give
\[
 \overline h:=\int_S h\,d\sigma\le n c_n,\qquad \sup_S F=1 .
\tag{5}
\]
Equations (3)–(4) imply
\[
 \overline h\ge
 m\int_S f\,d\sigma+(m+1)\int_S f|\nabla_S\log\rho_P|^2\,d\sigma .
\tag{6}
\]

If \(n\ge4\), simply drop the last term. Since \(\int f=\int F=\int (1/h)\ge1/\overline h\), (6) forces \(\overline h^2\ge n-1\). But \((n c_n)^2<n-1\) for \(n\ge4\): the bases are \(4 c_4=16/(3\pi)\), \(5 c_5=15/8\); and \(c_{n+2}=n c_n/(n+1)\) by the sphere-coordinate integral. The inequality propagates in steps of two since \((n+2)^2(n-1)<(n+1)^3\). This contradicts (5).

In \(n=3\), the right side of (6) equals
\[
 \int_{S^2}(2\rho_P^2+3|\nabla_S\rho_P|^2)\,d\sigma .
\tag{7}
\]
Choose one John contact direction \(u\), for which \(F(u)=1\). Use latitude \(t=\langle w,u\rangle\) and angle \(\theta\) in the perpendicular plane, and let \(g(t)=(\int_0^{2\pi}\rho_P(t,\theta)^2\,d\theta/(2\pi))^{1/2}\). Then \(g\) is even, \(g(0)^2=F(u)=1\) and (7) is at least \(\int_{-1}^1[2g^2+3(1-t^2)|g'|^2]\,dt/2\). The last claim follows from Cauchy–Schwarz on the latitude circle for \(g'\), the sphere metric coefficient \(1-t^2\) of the squared latitude derivative, and dropping the angular derivative term. The area element in these coordinates is \(dt\,d\theta\), and the Lipschitz \(\rho_P\) is enough for these weak derivatives on \((-1,1)\).

For any such even \(g\), the Legendre expansion (ordinary Legendre polynomials \(P_\ell\)) gives
\[
 |g(0)|^2\le
 \left(\frac12+\sum_{r\ge1}\frac{(4r+1)P_{2r}(0)^2}{2+3(2r)(2r+1)}\right)
 \int_{-1}^1[2g^2+3(1-t^2)|g'|^2]\,\frac{dt}{2}.
\tag{8}
\]
Indeed \(\sqrt{2\ell+1}P_\ell\) are orthonormal for \(dt/2\) with Dirichlet-form eigenvalue \(\ell(\ell+1)\). Integration by parts for bounded \(g\) identifies the derivative coefficients, the endpoint factor \(1-t^2\) removing the boundary terms. The differentiated polynomials span all polynomials and after eigenvalue normalization form a complete orthonormal basis for measure \((1-t^2)dt/2\). Hence the partial sums converge in the quadratic form norm and consequently locally in \(H^1(-1,1)\), permitting evaluation at zero. Weighted Cauchy–Schwarz on the even coefficients proves (8). One has
\[
 P_{2r}(0)^2=\left(4^{-r}{2r\choose r}\right)^2\le(3r+1)^{-1}.
\]
This follows by induction from the successive binomial ratio \((2r+1)/(2r+2)\), whose square is at most \((3r+1)/(3r+4)\). Thus the constant in (8) is at most
\[
 \frac12+\frac29\sum_{r\ge1}\frac1{r(2r+1)}
 =\frac12+\frac49(1-\log 2)<\frac23 .
\]
So \(g(0)^2=1\) forces (7) to exceed \(3/2\), whereas (5) gives \(\overline h\le3c_3=3/2\). This contradicts (6), completing the polytopal proof.

## 3. Generic conclusion

On origin-symmetric full-dimensional convex bodies, Hausdorff convergence gives uniform radial convergence, and hence uniform convergence of \(F\), of \(1/F\) and Hausdorff convergence of \(L=\kappa_{n-1}(IK)^\circ\). For example, when the limit contains a fixed ball about zero, uniform convergence of support functions gives two-sided dilational containment with factors tending to one, which directly gives radial convergence. The zonoid class is closed by its definition as the Hausdorff closure of zonotopes, so the obstruction class is open. Origin-symmetric polytopes are dense in this topology and all belong to the obstruction class, proving density. The assertion in the Banach–Mazur compactum follows as well: the property is linear-invariant, and affinely normalized representative bodies converging in Banach–Mazur distance can be chosen Hausdorff-convergent, using the defining two-sided linear containments. Thus this proves the original generic failure of integral-geometric Busemann area in its full \(n\ge3\) range, not a characterization of the remaining smooth class.

*Exact draft for hostile review. No assertion about signed Crofton measures or generalized zonoids.*
