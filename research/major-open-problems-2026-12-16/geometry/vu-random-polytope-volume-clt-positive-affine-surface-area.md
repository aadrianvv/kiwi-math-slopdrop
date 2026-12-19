# Van Vu's volume CLT for every convex body of positive affine surface area

Research proof, 19 December 2026; not externally refereed.

**Internal priority correction.** [R551 on `main`](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/random-convex-hulls/r551-random-hull-mixed-gaussian/LOG-CONCAVE.md) already gives a stronger mixed Gaussian approximation: for the uniform distribution on any fixed convex body, its missing-probability coordinate is the missing volume divided by the container volume. Its marginal therefore implies the scalar volume CLT with no positive-affine-area assumption. This manuscript is an unranked alternate proof in the positive-affine-area case; its radial localization and nested coupling are retained as tools. No scalar novelty or unresolved zero-affine-area scalar case is claimed relative to the repository.

**Alternate proof, positive affine surface area.** Fix \(d\ge2\) and a convex body \(K\subset\mathbb R^d\) with positive affine surface area
\[
 \Omega(K)=\int_{\partial K}\kappa_K(p)^{1/(d+1)}\,d\mathcal H^{d-1}(p)>0 ,
\]
where \(\kappa_K\) is the generalized Gauss–Kronecker curvature. Let \(P_n\) be the convex hull of \(n\) independent uniformly distributed points in \(K\), or of a Poisson sample of mean \(n\). In either case,
\[
 \frac{|P_n|-\mathbb E|P_n|}{\sqrt{\operatorname{Var}|P_n|}}\ \Longrightarrow\ N(0,1).
\]
There are no global smoothness, strict convexity, or rolling-ball hypotheses; the positively curved Alexandrov points need not contain an open smooth patch. The body is fixed, and we do not claim a uniform rate over all positive-\(\Omega\) bodies, a leading variance constant, or a face-count CLT. The argument also establishes that for **every** convex body the standard nested fixed-count/Poisson coupling has squared volume error \(o(n^{-1}w(1/n))\), uniformly in volume-one bodies in each fixed dimension.

[Van Vu, AIM Algorithmic Convex Geometry Problem 3, 2007 workshop list compiled by Navin Goyal, p. 1](https://aimath.org/WWN/convexgeometry/convexgeometry.pdf#page=1) asks whether the volume CLT holds for arbitrary \(K\) of fixed dimension, and records the then-known smooth and polytopal cases. See also [Vu, GAFA 15 (2005), p. 1285](https://doi.org/10.1007/s00039-005-0541-8). The smooth Poisson and fixed-size theorems are [Reitzner 2005](https://doi.org/10.1007/s00440-005-0441-8) and [Vu 2006](https://doi.org/10.1016/j.aim.2005.11.011); the polytopal theorem is [Bárány–Reitzner 2010](https://doi.org/10.1214/09-AOP514). [Pardon 2011, Theorem 1.1 and Corollary 1.3](https://projecteuclid.org/journals/annals-of-probability/volume-39/issue-3/Central-limit-theorems-for-random-polygons-in-an-arbitrary-convex/10.1214/10-AOP568.pdf#page=2) already proves the full planar result, quantitatively and uniformly. The proof given below applies in higher dimensions with positive affine surface area; R551 is the stronger repository result. The new input from [Kiwi R191](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md) is a localized *variance* cutoff for the discarded directions, not just localization of their mean.

## 1. Reduction and radial wet-volume convergence

Scale to \(|K|=1\), put an interior point at \(0\), and write \(B(0,r_0)\subset K\subset B(0,R_0)\). For uniform estimates use the volume-preserving affine normalization from John's ellipsoid so that \(r_0,R_0\) can be bounded below and above in terms of \(d\) (volume is one). Write \(W(t)\) for points in a cap of volume at most \(t\), and \(w(t)=|W(t)|\). The common-cap relation \(R_t(x,y)\) holds when \(x,y\) are in the same cap of volume at most \(t\), and \(V_t(x)=\int_K R_t(x,y)\,dy\). Both arguments are in \(W(t)\) on this relation. We use R191 §§2–5 for the \(L^2\) operator norm \(\|R_t\|_{2\to2}\le C_d t\), the integrated bound \(\int V_t\le C_d t\,w(t)\) (by \(\|V_t\|_2\le C_d t\sqrt{w(t)}\) and its support \(W(t)\)), the scale inequality \(w(at)\le C_d a^d w(t)\) for \(a\ge1\) and small \(t\), and the dyadic visible-facet estimate (8) there. We also use the variance lower bounds \(\operatorname{Var}|P_n|\ge c_d n^{-1}w(1/n)\), for both models, due to [Bárány–Reitzner, Theorems 1.3 and 2.1](https://www.renyi.hu/~barany/cikkek/121.pdf#page=4).

For a Borel \(E\subset\partial K\) let \(D_E=\{\lambda p:p\in E,\ 0<\lambda\le1\}\), and \(\Omega(E)=\int_E \kappa_K^{1/(d+1)}d\mathcal H^{d-1}\). The relevant form of [Schütt–Werner 1990, Theorem 1 and Lemma 3](https://case.edu/artsci/math/werner/publications/ConvFloatB.pdf#page=2) is
\[
 t^{-2/(d+1)} |W(t)\cap D_E|\ \longrightarrow\ c_d'\Omega(E)\qquad
 \text{for every Borel }E. \tag{1}
\]
Indeed \(W(t)\), up to a null set, is the complement in \(K\) of its floating body \(K_t\). For small \(t\), write \(\lambda_t(p)p\) for the radial intersection with \(\partial K_t\). By the radial Jacobian (the cone formula of their Lemma 3, applied on a measurable subset), the measures in (1) have densities
\[
 \frac{\langle p,\nu(p)\rangle}{d}\,\frac{1-\lambda_t(p)^d}{t^{2/(d+1)}}
\]
with respect to boundary area. Their Theorem 1 gives pointwise convergence almost everywhere to \(c_d'\kappa_K^{1/(d+1)}\) and convergence of the integrals to its integral. For nonnegative densities this gives \(L^1\) convergence by Scheffé's lemma, so even sets with non-null boundary cause no restriction. In particular \(w(1/n)\sim c_d'\Omega(K)n^{-2/(d+1)}\).

## 2. Negligible variance on small affine-area direction sets

Let \(\Pi_n\) denote the Poisson hull and \(X_{F,n}=|D_F\setminus\Pi_n|\) for any Borel \(F\subset\partial K\). For any fixed \(A_*>4\), the following bound is uniform in \(F\) and all sufficiently large \(n\) (depending on \(A_*\)):
\[
 \operatorname{Var}X_{F,n}\le \frac{C_d}{n}
 \left(A_*^2\,|W(A_*/n)\cap D_F|+e^{-c_d A_*}w(1/n)\right)+C_d e^{-c_d n}. \tag{2}
\]
To prove it, apply the Poisson Poincaré inequality [Last–Penrose, Theorem 18.7](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf#page=205) with an independent uniform add-one point \(x\), bounding the variance by \(n\) times the mean squared change. Condition on the old sample count \(m\in[n/2,2n]\), so that the old hull is full dimensional almost surely for large \(n\). Any newly gained \(y\) outside that hull violates some old facet inequality; if \(y\) now belongs to the enlarged hull, \(x\) must violate the same inequality. If this cap has volume \(\le A_*/n\), the gained volume in \(D_F\) is bounded by the integral of the common-cap relation against \(1_{W(A_*/n)\cap D_F}(y)\). Its squared \(L^2(dx)\) norm is at most \(C_d(A_*/n)^2|W(A_*/n)\cap D_F|\).

For any other gained points use the sum of volumes of old visible caps of size \(>A_*/n\). The bound of R191 (8) on the mean squared count in the volume bands ending at \(t_j=2^j/m\), the \(L^2\) triangle inequality, and the wet-part scale inequality show that this term has mean square at most \(C_d n^{-2} e^{-c_d A_*}w(1/n)\): only \(2^j>A_*/2\) enter, and the summands in its \(L^2\) norm are bounded by \(C_d n^{-1}\sqrt{w(1/n)}\) times a fixed polynomial in \(2^j\) times \(e^{-c2^j}\). Counts outside \([n/2,2n]\) have exponentially small probability, and an add-one change in volume is at most one. This proves (2). In particular, with \(s_n^2=n^{-1}w(1/n)\), (1) gives
\[
 \limsup_n \frac{\operatorname{Var}X_{F,n}}{s_n^2}
 \le C_d\left(A_*^{2+2/(d+1)}\frac{\Omega(F)}{\Omega(K)}+e^{-c_d A_*}\right). \tag{3}
\]

## 3. Uniformly localized caps at tangent-ball sandwich points

For an integer \(j\ge1\), let \(E_j\) be the points \(p\in\partial K\) with a unit vector \(\nu\) such that
\[
 p-j^{-1}\nu+j^{-1} B^d\ \subset K\ \subset p-j\nu+j B^d, \tag{4}
\]
where \(B^d\) is the unit ball. These are increasing compact sets, by compactness of the normals and nesting of balls tangent at the same point. Their union contains every positively curved Alexandrov point. To check the latter assertion, use coordinates at \(p\) with boundary locally the graph of a convex function over its tangent plane. The local lower graph is between \(c|z|^2\) and \(C|z|^2\), with positive vertical thickness above it, from twice differentiability and the positive definite Alexandrov Hessian. This local chart exists at points of unique supporting normal: the orthogonal projection of \(p\) in tangent coordinates lies in the interior of the projection of \(K\), since a supporting plane to the projection there would supply another supporting normal to \(K\); the vertical fibre then contains an interior point. A small inward tangent ball fits from the upper quadratic bound (its lower graph is at least \(|z|^2/(2r)\) at radius \(r\)). For a containing tangent ball of radius \(R\), it suffices that \(|y-p|^2\le 2R\langle p-y,\nu\rangle\) for all \(y\in K\). Near \(p\) this follows with large \(R\) from the lower quadratic bound. No other point of \(K\) lies on the tangent plane, since the segment to \(p\) would contradict that bound. Outside the local neighborhood the denominator is thus bounded below by compactness. This proves (4) for some \(j\) at each such \(p\), so \(\Omega(\partial K\setminus E_j)\downarrow0\).

**Cap localization.** Fix \(j\). If a sufficiently small cap \(C=K\cap\{y:u\cdot y\ge h\}\), \(|u|=1\), of volume \(\le t\), contains \(x=(1-\ell)p\) with \(p\in E_j\), \(0\le\ell\le1\), then
\[
 \ell\le C_{K,j} t^{2/(d+1)},\qquad C\subset B(p,C_{K,j}t^{1/(d+1)}). \tag{5}
\]
First \(B(x,\ell r_0)\subset K\), so the cap containing \(x\) contains at least half the volume of this ball and \(\ell=O(t^{1/d})\). Use (4) with inner radius \(r=j^{-1}\) and outer \(R=j\). The signed height \(H_{\rm in}=u\cdot p+r(1-u\cdot\nu)-h\) of the cap in the inner ball is at most \(Ct^{2/(d+1)}\) by the ordinary ball-cap volume bound (this remains true if the signed height is nonpositive). Since \(h\le u\cdot x\),
\[
 r(1-u\cdot\nu)+\ell u\cdot p \le H_{\rm in}\le Ct^{2/(d+1)}.
\]
Together with the preliminary bound on \(\ell\), this forces \(u-\nu\to0\) uniformly. Because \(\nu\cdot p\ge r_0\), for small \(t\) one has \(u\cdot p\ge r_0/2\). The two terms are now nonnegative, giving \(\ell\le Ct^{2/(d+1)}\), \(|u-\nu|\le Ct^{1/(d+1)}\). The outer ball has cap height \(H_{\rm out}=H_{\rm in}+(R-r)(1-u\cdot\nu)\le Ct^{2/(d+1)}\). Each point there is within \(\sqrt{2R H_{\rm out}}\) of the cap tip \(p-R\nu+Ru\), which is within \(R|u-\nu|\) of \(p\). This proves (5).

## 4. A fixed good direction set has a normal approximation

Take \(t_n=C_*\log(n)/n\) with \(C_*\) sufficiently large. With arbitrarily high inverse-polynomial probability every open cap of volume at least \(t_n\) has an old sample point, in both models and uniformly for fixed counts in \([n/2,2n]\). Here is a direct net proof. Use a direction net of mesh \(c_{K}t_n\), \(O_{K,d}(t_n^{-(d-1)})\) points, and for each net direction the cap of volume \(t_n/2\). To place one of these inside a cap of volume at least \(t_n\), take a nearby normal and first shift the cutting threshold inward by raising it by \(2R_0\) times the mesh. The shifted cap is contained in the original open cap, and its volume differs from that of the original by at most \(C_d R_0^d\) times the mesh, by the slab bound for \(K\subset B(0,R_0)\). It still has volume \(\ge3t_n/4\). Its smaller cap of volume \(t_n/2\) is one of the net tests. Use the union bound and the binomial or Poisson empty probability \(\le e^{-nt_n/4}\). In John's position the constants for this test can be uniform.

For fixed \(j\), let \(Z_{j,n}\) be the integral over \(D_{E_j}\) of the indicator that there exists a cap of volume \(<t_n\) with \(x\) strictly in its exterior open halfspace and with no Poisson sample point in that open halfspace. Off an event of probability \(O(n^{-B})\) for any prescribed \(B\), this equals \(X_{E_j,n}\). Indeed every outside point strictly separates from the finite hull, so an open sample-free cap containing it exists, and the net event ensures it has volume \(<t_n\). Conversely strict containment in a sample-free halfspace excludes a point from the hull. The event is measurable: one may raise the cutting threshold slightly while retaining the point, making all sample inequalities strict, then approximate by rational parameters; the strict cap-size condition is preserved. These replacements are also valid when testing a deterministic observation neighborhood, since all relevant caps are contained in it by (5).

Use a fixed Euclidean cube grid of side \(u_n=t_n^{1/(d+1)}\), and decompose \(Z_{j,n}\) into variables indexed by the cubes meeting \(E_j\), assigning \(x\) by its radial boundary anchor. The number of cubes is \(O_{K,d}(u_n^{-(d-1)})\): the union lies in a fixed multiple of \(u_n\) boundary tube, whose volume is \(O_{K,d}(u_n)\), by inner and outer homothetic comparisons using \(B(0,r_0)\subset K\). By (5) each cube variable is determined by Poisson points at distance at most \(C_{K,j}u_n\) from its grid cube. Disjoint families of such sampling neighborhoods give independence, hence a dependency graph of bounded degree \(C_{K,j,d}\). Each cube's integrand is supported on radial depths \(O(t_n^{2/(d+1)})\). Its anchor area is \(O_d(u_n^{d-1})\), since the boundary portion inside a cube lies on the boundary of the convex intersection of \(K\) with a slightly enlarged cube, whose area is at most that of the enlarged cube by surface-area monotonicity. The radial volume formula shows each variable is bounded by \(C_{K,j}t_n\).

By (3), first choosing a fixed large \(A_*\) and then taking \(j\) large gives
\[
 \lim_{j\to\infty}\limsup_n \frac{\operatorname{Var}X_{\partial K\setminus E_j,n}}{s_n^2}=0. \tag{6}
\]
The lower bound for \(\operatorname{Var}|P_n|\) from §1, the centered \(L^2\) triangle inequality, and the \(O(n^{-B})\) truncation error (both regional volumes are between 0 and 1) imply \(\operatorname{Var} Z_{j,n}\ge c\,s_n^2\) for all sufficiently large fixed \(j\), then large \(n\). Here \(s_n^2\asymp_K n^{-(d+3)/(d+1)}\). For any fixed cumulant order \(k\ge3\), only connected tuples of cube variables contribute to the \(k\)-th cumulant. Their count is \(O_{K,j,k}(u_n^{-(d-1)})\) by bounded degree, and their cumulants are bounded by \(C_{K,j,k}t_n^k\) by the joint cumulant expansion. After centering and dividing by the standard deviation, the \(k\)-th cumulant is therefore bounded in absolute value by
\[
 C_{K,j,k}\frac{t_n^{\,k-(d-1)/(d+1)}}{s_n^k}
 =O_{K,j,k}\!\left(n^{(1-k/2)(d-1)/(d+1)}(\log n)^{\,k-(d-1)/(d+1)}\right)\longrightarrow0 .
\]
The moments converge to those of the normal, giving a CLT for each of these fixed \(j\).

Finally use (6) to pass to the full volume. The centered full missing volume differs from the centered \(Z_{j,n}\) by a random variable of \(L^2\) norm \(o_j(1)s_n\) in upper limit in \(n\). The two standard deviations also differ by at most that amount. Since the full standard deviation is at least \(c s_n\), the standardized variables differ in \(L^2\) by \(o_j(1)\). Test bounded Lipschitz functions, take \(n\to\infty\) for sufficiently large fixed \(j\), and then \(j\to\infty\). This yields the Poisson CLT for missing volume and hence, by a change of sign, for volume.

## 5. All-body fixed-count/Poisson \(L^2\) transfer

Use one infinite i.i.d. uniform sequence and an independent Poisson \(N\) of mean \(n\). Conditional on \(N\), let the first \(m=\min(N,n)\) points be old and the next \(k=|N-n|\) fresh. On the net event of §4 for the old hull and when \(m\ge n/2\), choose at each gained point \(y\) an old violated facet. There must be a fresh point in its exterior open halfspace for \(y\) to be in the new hull. That old cap has volume \(<t_n\), so
\[
 0\le |P_{m+k}|-|P_m|\le\sum_{\ell=1}^k V_{t_n}(x_\ell).
\]
The inequality holds for the entire simultaneous insertion, without assuming add-one subadditivity as a function of the old hull. Even when the net event depends on the old points, the fresh points are independent uniforms conditional on \(N\); dropping the event in the square bound gives
\[
 k\int V_{t_n}^2+k(k-1)\left(\int V_{t_n}\right)^2
 \le C_d t_n^2\big(k w(t_n)+k^2 w(t_n)^2\big).
\]
The squared discrepancy off the net or count event is at most 1, with negligible probability. Since \(\mathbb E k\le\sqrt n,\ \mathbb E k^2=n\), the resulting bound after division by \(s_n^2=n^{-1}w(1/n)\) is at most a constant times
\[
 n^{-1/2}(\log n)^{d+2}+(\log n)^{2d+2}w(1/n)+o(1)=o(1).
\]
For uniformity, \(w(t)\le C_d t^{1/d}\) follows in John's position from the interior ball \(B((1-\ell)p,\ell r_0)\) used in (5), and \(w(1/n)\ge1/n\) by taking one cap of this volume. Thus no positive-affine-area assumption was used in this transfer. The two centered volumes and their standard deviations differ by \(o(s_n)\) in \(L^2\) and in absolute value, respectively. Their true standard deviations are at least \(c_d s_n\), so the Poisson CLT implies the fixed-count CLT with its own mean and variance.
