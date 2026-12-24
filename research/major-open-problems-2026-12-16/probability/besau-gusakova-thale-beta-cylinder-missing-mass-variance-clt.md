# Exact variance and a central limit theorem for missing mass in a beta cylinder

Fix \(p\ge2,\ q\ge1\). On \(K=B^p\times[0,1]^q\) use the probability law
\[
 d\mu(x,z)=c_{\beta,p}(1-|x|^2)^\beta{\bf1}_{|x|<1}\,dx\,d\nu(z),\qquad \beta>-1,
\]
where \(\nu\) is the product of \(q\) normalized one-dimensional densities proportional to \(z_i^{b_i}(1-z_i)^{c_i}\) on \((0,1)\), \(b_i,c_i>-1\). These exponents need not be the same at the two ends. Let \(P_n\) be the convex hull of \(n\) independent \(\mu\)-points or of a Poisson process of intensity \(n\mu\). Put \(Z_n=\mu(K\setminus P_n)\), \(m=p-1\), \(a=\beta+1\), \(Q=m+2a\). There is a finite positive constant \(\mathcal V\), specified below, such that in either model
\[
 {\rm Var}(Z_n)\sim \mathcal V\,n^{-1-2a/Q},\qquad
 \frac{Z_n-\mathbb E Z_n}{\sqrt{\mathcal V\, n^{-1-2a/Q}}}
                          \ \Longrightarrow\ N(0,1).             \tag{1}
\]
For uniform sampling this is also the volume theorem after restoring the volume of \(K\). The cylinder has zero \(d\)-dimensional affine surface area in the uniform case (\(d=p+q\)); this is not an application of a positive-curvature or positive-affine-area theorem.

**Priority and scope.** [Besau–Gusakova–Thäle (2024), the product beta model, Figure 1.1 and §5](https://arxiv.org/abs/2411.19163) give mean-asymptotic questions and a distinct facet-variance question (Open Problem 5.6). This paper concerns **missing probability mass**, not facet-count variance or a literal solution of their Open Problem 5.6. Its model includes the single curved ball block and interval marks of their examples, also with negative integrable weights. The new ingredient behind (1) is an anisotropic small-mark localization and variance summation; no finite list of interior compact cutoffs can by itself justify the variance on the whole cylinder. A focused search found no matching exact mass variance and CLT for this model.

## 1. The local process and the constant

Put \(F(r)=c_{\beta,p}\int_r^1 s^{p-1}(1-s^2)^\beta\,ds\), so
\[
 F(r)\sim c_* (1-r)^a,\qquad c_*=\frac{2^\beta c_{\beta,p}}a .
\]
For \(u\in\mathbb S^{m}\), let \(R_n(u,z)\) be the greatest \(r\in[0,1]\) with \((r u,z)\in P_n\), set to zero when none exists, and use the score \(F_n(u,z)=F(R_n(u,z))\). This is a decreasing function of the point configuration. When \((0,z)\in P_n\), its integral over \(u\) against unnormalized spherical area is the missing \(\mu_{\beta,p}\)-mass of the slice at \(z\). We control the exceptional slices below.

Let \(\Pi\) be the Poisson process on \((v,H,z)\in\mathbb R^m\times\mathbb R\times[0,1]^q\) with intensity
\[
          c_{\beta,p}(2H-|v|^2)_+^\beta\,dv\,dH\,d\nu(z);
\]
the density means zero on \(2H\le |v|^2\), including when \(\beta<0\). Let \(A(v,z)\) be the lower height of the closed convex hull over \((v,z)\), and let \(Y(v,z)=c_*(A(v,z)-|v|^2/2)^a\), for \(z\in(0,1)^q\). The localization below proves finiteness of this lower height in the interior, hence continuity there by convexity. The field \(Y\) is stationary in \(v\) under parabolic translations \((v,H)\mapsto(v+w,H+w\cdot v+|w|^2/2)\). The variance constant is
\[
 \mathcal V = |\mathbb S^m|\int_{\mathbb R^m}
      \int_{(0,1)^q}\!\int_{(0,1)^q}
       {\rm Cov}(Y(0,z),Y(v,z'))\,d\nu(z)\,d\nu(z')\,dv.          \tag{2}
\]

## 2. A deterministic small-mark localization

Partition each mark interval into a central interval \([1/4,3/4]\) and the two reflected sequences of dyadic intervals \([l,2l]\), \(l=2^{-j}, j\ge3\), ignoring or assigning their null endpoints. (The first such interval is \([1/8,1/4]\).) Let \(D\) denote any resulting mark box, with mass \(L=\nu(D)\). Use endpoint reflections separately by box so the noncentral coordinates of \(D\) are near zero. In a coordinate with target \([l,2l]\), choose a low mark interval inside \([l/4,l/2]\) and a high one inside \([7/8,15/16]\). In a central coordinate choose low and high intervals inside \([1/16,1/8]\) and \([7/8,15/16]\). All \(2^q\) product mark groups have mass at least \(c L\) by the power densities. For a target \(z\in D\) and a vertical covector \(b\in\mathbb R^q\), use the group high in each positive \(b_j\) direction and low in each negative direction. For all \(z'\) in that group,
\[
                 b\cdot(z'-z)\ge c\,\sup_{w\in[0,1]^q}b\cdot(w-z)\ge0.       \tag{3}
\]
Indeed a low group lies at a fixed positive fraction of the distance from \(z_j\) to zero along that direction, and a high group likewise for the distance to one; each central coordinate has fixed margins. Reflections do not change this fact.

At a leading direction \(u\), write physical coordinates \(s=\operatorname{proj}_{u^\perp}x\), \(H=1-u\cdot x\). Every point of \(B^p\) obeys \(H\ge |s|^2/2\). Put \(\epsilon_L=(nL)^{-1/Q}\) for \(nL\ge1\), and choose \(\rho=R\epsilon_L\) with \(R\) above a sufficiently large fixed constant and \(\rho\) below a sufficiently small fixed constant. Require witness points in each mark group and each of finitely many tangential boxes about the locations \(\pm\rho e_j\), \(1\le j\le m\), with normal heights in \([C_1\rho^2,C_2\rho^2]\) for fixed sufficiently large \(C_1<C_2\). The boxes can be chosen so that the tangential convex hull in each mark group contains a ball of radius \(c\rho\) about zero. They lie inside \(B^p\) with \(1-|x|^2\asymp\rho^2\), so every witness patch has \(\mu\)-mass at least \(c L\rho^Q\), including for \(\beta<0\). The probability any is empty is at most \(C e^{-cR^Q}\) for either sample model.

On success the local hull, using only
\[
                              |s|\le C_3\rho,\qquad 0\le H\le C_3\rho^2,      \tag{4}
\]
has a lower height \(A_0(s_0,z)\) at every \(|s_0|\le c'\rho,\ z\in D\). In fact their projections are interior to the projected witness hull: for a linear functional in \((s,z)\), choose the vertical sign group in (3) and then a tangential witness with strictly larger value in any nonzero tangential direction, using the ball in the witness projections. The strict positive vertical margin for nonzero vertical direction gives the remaining case. The heights there satisfy \(0\le A_0\le C_2\rho^2\).

Take any affine lower supporting function \(A_0+\ell\cdot(s-s_0)+b\cdot(z'-z)\) at such a point. In the sign group of (3) one may average witnesses with tangential barycenter \(s_0\) (the tangential convex hull has the required ball). Their average height is \(O(\rho^2)\); hence (3) bounds the maximum vertical increment over the **entire mark cube** by \(C\rho^2\). In the same group one can choose a tangential witness with \(\ell\cdot(s-s_0)\ge c\rho|\ell|\) and nonnegative vertical increment, bounding \(|\ell|\le C\rho\). With \(C_3\) sufficiently large, all points outside (4) are then above this supporting plane: for large \(|s|\) the quadratic bound \(H\ge |s|^2/2\) wins against \(C\rho^2+C\rho|s|\), and in the remaining region a large \(H\) also wins. So the local height agrees exactly with the global lower height. The constants are independent of the mark depths.

For \(F_n(u,z)\) the radial line has \(s=0\). The construction also works jointly for directions \(u'\) within \(c''\rho\) of \(u\). In that case the ray at fixed mark \(z\) has tangential coordinate \(\ell_r=r\operatorname{proj}_{u^\perp}u'\) and height \(1-r(u\cdot u')\). In the interval \(1-C\rho^2\le r\le1\) these coordinates stay in the lower-envelope neighborhood. The difference of height and lower envelope changes continuously from nonnegative to nonpositive, decreasing strictly by the tangential slope bound and \(u\cdot u'\) near one. At its zero the point lies in the local hull, and points farther out lie below the global lower envelope. Thus the local rule determines exactly the outer radial reach; it gives \(F_n(u',z)\le C\rho^{2a}\). This applies to every direction of a small angular cell and to the whole mark box with the same witnesses about its angular center.

## 3. Variance bounds uniform down to the mark boundary

For each \(D\) with \(nL\ge1\), the preceding construction gives, for fixed \((u,z)\), bounded moments of every fixed order for \(F_n(u,z)/\epsilon_L^{2a}\), uniformly in \(D,n\). Indeed the tail at \(C R^{2a}\) is at most \(C e^{-cR^Q}\) up to \(R\) a small constant times \(1/\epsilon_L\); beyond that use the deterministic bound on \(F_n\) and a failure probability \(C e^{-c nL}\). Uniform constants cover the bounded range of \(nL\). Define a local version by taking the outer radial reach from the hull of points in (4), then applying \(F\) and clipping the score at \(C(R\epsilon_L)^{2a}\), with the constant large enough for agreement on success. This is a decreasing function of the points in a deterministic window, and agrees with the global score except on the witness failure. Hölder's inequality and the moment bounds give \(L^2\) error at most \(C\epsilon_L^{2a}e^{-c'R^Q}\).

For two directions at angular distance \(b\) and marks in the same box, use disjoint windows at radius parameter \(R\) a small constant times \(b/\epsilon_L\), clipping this parameter at a fixed small multiple of \(1/\epsilon_L\) if necessary. Locating the windows in angular space is legitimate because (4) requires small height as well as small tangential position. For bounded \(b/\epsilon_L\) use the moment bound directly. Poisson window functions are independent. In the binomial case disjoint-window clipped scores have **nonpositive covariance**: conditional on the two multinomial occupancy counts, point lists are independent and their expected decreasing scores are decreasing functions of their respective counts. The second count is binomial with the remaining sample size conditional on the first, so its expected decreasing score increases as the first count increases. The covariance of a decreasing function and an increasing function of one count is nonpositive. This proves in either sample model the upper bound
\[
 {\rm Cov}(F_n(u,z),F_n(u',z'))
       \le C\epsilon_L^{4a}\exp[-c(b/\epsilon_L)^Q]                 \tag{5}
\]
by the localized \(L^2\) comparisons (an absolute-value bound in the Poisson model). For larger angular distances where the window parameter is clipped, the exponential has the same order after reducing \(c\), by the bounded diameter of the sphere. Integrating gives for any measurable \(D'\subset D\),
\[
 {\rm Var}\!\left(\int_{D'}\int_{\mathbb S^m} F_n(u,z)\,dS(u)\,d\nu(z)\right)
       \le C L^2 (nL)^{-(m+4a)/Q}.                                \tag{6}
\]

Choose \(b_0\) strictly between \((m+4a)/(2Q)\) and 1, which is possible because \(m>0\). Drop all mark boxes with \(L<n^{-b_0}\). Their total \(\nu\)-mass is \(O(n^{-b_0}(1+\log n)^q)\): the masses are comparable to exponentials of negative positive linear combinations of the dyadic indices (choose the fixed side and exponents coordinatewise); the number of such indices in a log-mass shell of size one is polynomial in the shell's distance from zero. The dropped volume error is therefore \(o(n^{-(m+4a)/(2Q)})\) deterministically. On each retained box the axis belongs to the hull at all its marks, except with probability \(Ce^{-c nL}\). For this separate check, in each of the \(2^q\) mark groups require points in fixed small neighborhoods of a leading simplex surrounding 0 in the interior of \(B^p\). Taking a convex combination within a group gives a point over leading coordinate zero with a mark still in that group. Their mark convex hull contains \(D\), by (3). There are \(O((1+\log n)^q)\) retained boxes and \(nL\ge n^{1-b_0}\). Thus the score integral agrees with the actual retained missing mass except on an event with negligible \(L^2\) effect. This also handles rare empty Poisson samples.

Most importantly, for the complement of any fixed mark interior \(D_\delta=[\delta,1-\delta]^q\), Minkowski's inequality for centered integrals and (6) give, on the normalization in (1), an \(L^2\) bound by
\[
 C\sum_{D:\ D\not\subset D_\delta} L^{m/(2Q)}+o(1).
 \tag{7}
\]
The series over all boxes converges (it is a finite sum of products of geometric series), and its displayed tail tends to zero as \(\delta\downarrow0\).

## 4. Local limit, strictly positive variance, and Poisson normality

For fixed \(D_\delta\) all foregoing interior arguments hold with \(L\) comparable to one, uniformly (or choose low/high witness groups depending only on \(\delta\)). Put \(\epsilon=n^{-1/Q}\). Scale the points near a direction \(u\) by \(s=\epsilon v,\ H=\epsilon^2 h\). On bounded windows the intensity converges in \(L^1\) to that of \(\Pi\), since the normal density becomes
\[
       c_{\beta,p}(2h-|v|^2-\epsilon^2h^2)_+^\beta\,dv\,dh\,d\nu(z).
\]
For \(-1<\beta<0\) this \(L^1\) statement follows by splitting a thin slab around the zero of the parentheses: the axial derivative is uniformly bounded below on bounded windows, so the integral on a thickness-\(\eta\) value slab is \(O(\eta^{\beta+1})\) uniformly; outside, ordinary dominated convergence applies.

The finite-window Poisson configurations can thus be coupled to agree except on probability tending to zero. On witness success the lower envelope over the specified interior projections is continuous under these local configurations and their small coordinate changes. For instance the projection lies in the interior of the witness hull, and the supporting-plane bounds supply uniform local Lipschitz bounds, so Hausdorff convergence of finite hulls gives lower-height convergence there. To remove the fixed windows let \(R\to\infty\) using the exponential witness and moment bounds. The identical argument for \(\Pi\) on any compact set of interior projections (using finitely many witness centers) gives a finite lower height and these same local bounds almost surely. When \(u'\) has tangent coordinate \(\epsilon v\) relative to \(u\), the radial point \((r u',z)\) scales to tangent coordinate \(r v\to v\) and height \(\epsilon^{-2}(1-r)+|v|^2/2+o(1)\). Hence the normalized scores \(\epsilon^{-2a}F_n(u',z)\) have the joint local limits \(Y(v,z)\) for any fixed finite list; their fixed moments converge by the uniform higher moment bounds.

Rotational invariance, the tangent area Jacobian at scale \(\epsilon\), the absolute Poisson bound in (5) for interior marks, and dominated convergence now prove that the variance of the score integral restricted to \(D_\delta\), divided by \(\epsilon^{m+4a}\), tends to (2) restricted to \(z,z'\in D_\delta\). Equation (7) then proves the same unrestricted variance limit. To see directly that the constant is positive, the limiting scores are decreasing functionals of a Poisson process, so their covariances are nonnegative by Poisson association. At an interior \(z_0\), \(Y(0,z_0)\) is nonconstant: an empty region of small heights (finite intensity, because \(|v|^2/2\le h\)) forces the lower height to exceed a positive level, while a positive-probability finite witness configuration at still smaller heights makes it lower than that level. By continuity of the lower convex envelope in the interior and the uniform higher moments, covariance is positive in a neighborhood of \((v,z,z')=(0,z_0,z_0)\). The same variance bounds and nonnegative covariance give finiteness of (2).

The centered Poisson score on \(D_\delta\) obeys a CLT by a bounded local dependency graph. Cover the sphere by angular cells of diameter \(O(\epsilon)\) with separated anchors and comparable areas. For each cell replace its score integral by the localized clipped one, using witnesses about its anchor that work simultaneously on the cell and all of \(D_\delta\), at \(R=(A\log n)^{1/Q}\). With sufficiently large \(A\), the total probability of alteration is any specified inverse power of \(n\) (a union over \(O(\epsilon^{-m})\) cells), making the \(L^2\) error negligible. Local integrals are bounded by \(C R^{2a}\epsilon^{m+2a}=C R^{2a}/n\) per cell, and their dependency graph has maximum degree \(O(R^m)\). The variance is asymptotic to a positive constant times \(\epsilon^{m+4a}\), or order \(\epsilon^{-m}n^{-2}\), for each \(D_\delta\) with nonempty interior by the preceding positivity. Each cumulant of order \(j\ge3\) of the centered sum is bounded by the number \(O_j(\epsilon^{-m}(1+R^m)^{j-1})\) of connected tuples of cells, times \(O_j((R^{2a}/n)^j)\). This follows by the moment formula for a cumulant and its vanishing on disconnected tuples. After variance normalization it tends to zero, since \(m>0\). Thus moments converge to Gaussian moments and give the CLT. The centered tail estimate (7) and the variance limit extend it to \(Z_n\).

## 5. Fixed-count variance and normality

For a fixed \(D_\delta\), couple a size-\(n\) sample with the Poisson one using the same iid point sequence through indices \(n\) and \(N\), with independent \(N\sim\operatorname{Pois}(n)\). Use the same angular cells and deterministic cutoff above. Both configurations satisfy all their interior witness events except on an arbitrarily high inverse-power probability, by the Poisson and binomial vacancy bounds. A score can change only if its window contains an unmatched point. Every such point is in a radial shell of \(\mu\)-mass \(p_n=O(R^{2a}\epsilon^{2a})\), and belongs to at most \(O(R^m)\) windows by the angular net; each affected cell's integral is at most \(C R^{2a}/n\). The expected square of the number of unmatched shell points is \(O(\sqrt n\,p_n+n p_n^2)\), by conditioning on \(N\). Thus the squared difference of the compact-interior score integrals is bounded in expectation by a polylogarithmic factor times \(n^{-2}(\sqrt n\,\epsilon^{2a}+n\epsilon^{4a})=o(\epsilon^{m+4a})\), since \(\epsilon^{m+4a}=n^{-1}\epsilon^{2a}\). The rare witness-failure event is negligible by boundedness of missing mass and score integrals. This matches the compact-interior means to \(o(\epsilon^{(m+4a)/2})\), and transfers the variance and CLT there. Finally the binomial variance bound (6) and tail estimate (7), already proved without Poisson independence in that model, remove the compact-interior restriction and give exactly (1).
