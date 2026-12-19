# Large-circumradius Voronoi and Delaunay clusters are governed by one Poisson hyperplane cell

Let \(\Phi\) be a unit-intensity Poisson process on \(\mathbb R^d\), \(d\ge2\), let \(D(y)=\min_{p\in\Phi}|y-p|\), and let \(R_p=\sup_{y\in\operatorname{Vor}(p)}|y-p|\), with the cell centered at its nucleus \(p\). Write \(W_N=[0,N^{1/d}]^d\), let \(\sigma\) be spherical probability measure, and put
\[
 a_d=\frac{d^d\kappa_d}{(d+1)!}
 \int \left|\det\big[(u_j,1)\big]_{j=0}^{d}\right|
 {\bf1}_{\{0\in\operatorname{int}\operatorname{conv}(u_0,\ldots,u_d)\}}
       \prod_{j=0}^d\sigma(du_j)>0 .
\]
For \(b\in\mathbb R\) fixed, define \(r=r_N(b)\) by \(\kappa_dr^d=\log N+(d-1)\log\log N+\log a_d+b\).

Let \(T\) be the typical cell of a stationary isotropic Poisson hyperplane tessellation, centered at its incenter. Normalize the hyperplane process so the mean number of hyperplanes hitting \(B(0,s)\) is \(s\). Define
\[
 F(T)=f_{d-1}(T),\qquad
 G(T)=\#\{\text{vertices with }w>0\text{ of }
      \{(z,w):z\in T,\ 0\le w\le\operatorname{dist}(z,\partial T)\}\}.
\]
The two exceedance point processes converge **jointly**:
\[
 \left(\sum_{\substack{p\in\Phi\cap W_N\\R_p>r}}\delta_{p/N^{1/d}},
 \quad
 \sum_{\substack{y\in W_N:\,y\text{ is a Voronoi vertex}\\D(y)>r}}
             \delta_{y/N^{1/d}}\right)
 \ \Longrightarrow\
 \left(\sum_i F(T_i)\delta_{X_i},\ \sum_i G(T_i)\delta_{X_i}\right).
\]
Here the \(X_i\) form a Poisson process of intensity \(e^{-b}\) on the unit cube and the \(T_i\) are iid copies of \(T\), independent of the \(X_i\). The second process counts **all** large-circumradius Delaunay simplices by their circumcenters, not only those with circumcenter in the simplex. In dimension two \(G(T)=F(T)-2\) almost surely. These marks describe clusters counted once, not the multiplicity-biased marks obtained by sampling an exceedance in the limiting processes. If the Delaunay radius is instead defined by the *smallest enclosing ball* with free center, its exceedance process at the same threshold converges jointly to the simple process \(\sum_i\delta_{X_i}\).

**Priority and scope.** [Chenavier–Robert, Ann. Appl. Probab. 2018, §4.3](https://arxiv.org/pdf/1607.04075#page=19) and [the numerical illustration at the end of §5](https://arxiv.org/pdf/1607.04075#page=23) give a compound-Poisson framework and simulate the cluster-size laws. Their Gamma calculation for Delaunay radii uses the circumscribed sphere convention, whereas the free-center infimum displayed there is a different statistic; the results above distinguish both. [Calka–Chenavier 2014, Theorem 1(2c)](https://arxiv.org/abs/1304.0170) already gives the maximum law by coverage, and [Calka–d’Errico–Enriquez, Theorems 1 and 3](https://arxiv.org/pdf/2511.11189#page=3) prove the sharp typical-cell tail and the Voronoi extremal index \(1/(2d)\). [Hall 1985, Theorems 1–2](https://link.springer.com/content/pdf/10.1007/BF02451430.pdf#page=6) already gives the hyperplane-cell approximation to the geometry of a tiny vacant component and the coverage/compound vacancy-volume limit. [Aldous 1989, §§H1–H3](https://www.stat.berkeley.edu/~aldous/Book2/book.pdf#page=159) explains the planar tangent-line mechanism. The new identification here is the **joint integer marks**, requiring the stability of the visible nuclei and the interior Delaunay dual vertices, which is not a consequence of Hausdorff convergence of vacancies alone. In a [February 2024 seminar](https://lmpa.univ-littoral.fr/index.php?archive=2024&page_id=11), Rémi Peyre already described this random-polytope model, its relation to both large Voronoi circumradii and Poisson holes, and exact mean face counts; the abstract does not state the joint integer cluster-mark law. An [author seminar announcement, November 2026](https://www.usi.ch/it/feeds/36829) mentions ongoing joint work of Chenavier and Peyre on large Voronoi circumradii; no public cluster-size theorem from that work was located.

## 1. Local maxima and their exact Palm law

Almost surely every local maximum of \(D\) with positive value has exactly \(d+1\) nearest points, and their direction tuple \(u_0,\dots,u_d\) from the maximum satisfies \(0\in\operatorname{int}\operatorname{conv}(u_i)\). Indeed, if the origin were not in that interior, there would be a unit vector \(v\) with \(u_i\cdot v\le0\) at every nearest point. Moving a small distance along \(v\) then increases every squared distance to those points, while the other points have a positive distance gap locally. The converse follows by choosing a nearest point with \(u_i\cdot v\) bounded below uniformly over unit \(v\). The exact count and affine independence follow from Poisson general position (no \(d+2\) cospherical points, no \(d+1\) affinely dependent points).

Write \(R=D(x)\) for such a maximum, \(v=\kappa_dr^d\), \(t=\kappa_dR^d\), and \(e=t-v\). Spherical Blaschke–Petkantschin and Mecke give the one-point intensity
\[
  a_d\, dx\,t^{d-1}e^{-t}\,dt,\qquad t>v,
\]
with independent contact directions of density proportional to the determinant and interior indicator in the definition of \(a_d\). In fact the unordered \((d+1)\)-tuple supplies \(1/(d+1)!\); the radial Jacobian \(R^{d^2-1}dR\) times \((d\kappa_d)^{d+1}\) for the spherical surface measures becomes \(d^d\kappa_dt^{d-1}dt\); and the interior emptiness costs \(e^{-t}\). Consequently the mean number in \(W_N\) tends to \(e^{-b}\), and under this one-point Palm description \(e\Rightarrow E\sim\operatorname{Exp}(1)\), independent of the directions. Conditional on the empty ball and the contact tuple, the remaining points outside \(B(x,R)\), recorded as
\[
 \left(u_i,\ t_i=\kappa_d(|p_i-x|^d-R^d)\right),
\]
are **exactly** a Poisson process of intensity \(\sigma(du)\,dt_i\) on \(t_i>0\). The \(d+1\) contact points are included with \(t_i=0\).

## 2. Tangent component, nuclei, and roof vertices

Fix \(M<\infty,\eta>0\) and retain maxima with \(0<e\le M\) and \(\eta B\subset\operatorname{conv}(u_0,\dots,u_d)\). Let \(s_r=d\kappa_dr^{d-1}\). For \(\delta=|y-x|\le\eta r\), the contacts give
\[
 D(y)^2\le R^2+\delta^2-2R\eta\delta\le R^2-\eta r\delta .
\]
Since \(R-r\le M/s_r\), a fixed \(L=4(M+1)/\eta\) makes the annulus \(L/s_r\le|y-x|\le\eta r\) devoid of points of \(\{D>r\}\) for large \(r\). Thus the open component containing \(x\) is contained inside \(B(x,L/s_r)\). For \(y\) there any nearest nucleus satisfies \(|p-y|=D(y)\le R+|y-x|\), hence \(|p-x|\le R+2L/s_r\). Choose \(T_0=4L\); for large \(r\) it suffices to inspect the finitely many shell points with \(t_i\le T_0\) and the anchors. This description uses only the Poisson process within distance \(2r\) of \(x\).

In coordinates \(z=s_r(y-x)\) the radial-mass differences converge uniformly for this finite list and \(|z|\le L\):
\[
 \kappa_d(|p_i-x-z/s_r|^d-r^d)
       =e+t_i-u_i\cdot z+O_{M,\eta,d}(r^{-d}).
\]
Under a common realization of the Palm shell process, contact directions and coupled \(e\to E\), the limiting vacancy is the interior of
\[
 T=\{z:u_i\cdot z\le E+t_i\ \forall i\}.
\]
It lies inside \(B(0,M/\eta)\) at the retained parameters, and omitted shell points cannot define a facet or a minimum in the relevant ball. Every compact segment from 0 to a strict interior point stays in the actual component for all large \(r\), by uniform positivity. Every limit of actual component points belongs to \(T\). These facts imply Hausdorff convergence of its closure and allow the two combinatorial counts below.

*Voronoi nuclei.* Put \(f_i(z)=E+t_i-u_i\cdot z\). If \(f_i\) realizes the minimum at \(z\in T\), moving to \(z+f_i(z)u_i\) makes \(i\) tight and does not decrease any difference \(f_j-f_i\); for distinct unit normals the differences increase strictly if the move has positive length. Conversely, at a relative-interior point of facet \(i\) one can move a short way inward to a strict minimum of branch \(i\) inside \(T\). Each anchor defines a facet (test at \(z=Eu_i\)); the other planes almost surely are either facets or nowhere tight on \(T\), since a redundant touching plane would have its offset equal to one prescribed support value determined by the others. This is a null event by the diffuse shell offset, conditional on the directions and all the other planes. Therefore every limiting facet yields a strict actual nearest-nucleus witness along a segment in the component. Conversely any sequence of actual witnesses converging in the compact \(z\)-ball must limit to a minimum branch in \(T\) and cannot be a redundant plane. Hence the number of different nuclei whose Voronoi cells meet the component converges to \(F(T)\) (indeed eventually agrees on the Palm coupling).

*Delaunay circumcenters.* For every \((d+1)\)-subset of the finite list the equal-squared-distance equations in \(z\) are linear, and after normalization their coefficient differences converge to those of the affine equations \(f_i=f_j\). The latter have an invertible matrix almost surely, because the corresponding \(d+1\) directions are affinely independent. No \(d+2\) branches tie: conditional on the directions and all other offsets in such a list, at least one of the \(d+2\) has a continuous shell offset; the anchor list itself has only \(d+1\) members. A candidate equality never has height zero, since its solution \(z\) depends only on the \(t_i\) and directions and \(E\) is independent and diffuse. Thus the finite list of solutions with positive height, minimal among all branches, is stable. Those solutions are in the same actual component for all large \(r\), by the strict interior segment argument (also for their nearby perturbed locations). Conversely actual Voronoi vertices in that component have such limiting solutions. These are precisely the vertices at positive height of the roof \(0\le w\le\min_i f_i(z)=\operatorname{dist}(z,\partial T)\). The last equality is the distance-to-complement formula for the intersection of unit-normal halfspaces; redundant planes cannot add a roof face by the preceding minimum argument.

The law of \(T\) with no retention is exactly the incentered typical stationary hyperplane cell, by [Schneider–Weil, Theorem 10.4.6](https://www.math.u-szeged.hu/~kevei/tanitas/irodalom/Schneider%20%26%20Weil%20-%20Stochastic%20and%20Integral%20Geometry.pdf#page=497). Equivalently, its inball contacts can be defined by applying Mecke to the oriented \((d+1)\)-tuples of supporting hyperplanes, using the change of offsets \(h_i=u_i\cdot x+E\) with Jacobian \(\lvert\det[(u_i,1)]\rvert\); the interior convex-hull indicator is the incenter test, the void probability is \(e^{-E}\), and the rest of the hyperplanes lie independently at offsets beyond \(E\).

## 3. Global cluster process and boundary accounting

For retained maxima \(x,y\), use the contact bound at **both** centers to get
\[
 R_y^2\le R_x^2+|x-y|^2-2R_x\eta|x-y|,\qquad
 R_x^2\le R_y^2+|x-y|^2-2R_y\eta|x-y|.
\]
For distinct maxima this forces \(|x-y|\ge\eta(R_x+R_y)\ge2\eta r\).

The probability of *any* pair of points in \(W_N+B(0,8r)\) with \(D(x),D(y)>r\) and \(\eta r\le|x-y|\le Cr\) tends to zero, for each fixed \(C>\eta\). Indeed, round each center to a mesh-one lattice point. Two balls of radius \(r-O_d(1)\) must then be empty, their center separation is \(\ge\eta r/2\), and their union volume is \(\ge(1+c_\eta)\kappa_dr^d\) for large \(r\). There are \(O_{C,d}(Nr^d)\) candidate pairs; the void bound and \(\kappa_dr^d\sim\log N\) imply the claim with a power saving. The same count within one pair of cubes of side \(r\), at bounded lattice cube distance, is \(O_{C,d}(r^{2d})\).

Partition \(W_N\) into cubes of side \(r\) (clipping at the boundary). By §2 every retained maximum's mark is local within \(2r\); the occupied-cube indicators therefore have a dependency graph of bounded degree. Their probabilities are \(O(r^d/N)\) by §1. The sum of joint probabilities across adjacent occupied cubes is \(O(Nr^d e^{-(1+c_\eta)\kappa_dr^d})=o(1)\), by the deterministic separation and the local mesh bound. The same bound handles two retained maxima in the same cube; the number in any one cube is deterministically \(O_{\eta,d}(1)\). Consequently the local-dependence Poisson approximation applies (e.g. [Arratia–Goldstein–Gordon, Theorem 2](https://doi.org/10.1214/aop/1176991491)). For marks one uses indicators for any finite disjoint partition of the mark space in each cube, mutually exclusive after keeping only one center per cube; the sum of dependency errors is bounded by the same two estimates. Spatial and mark intensities follow from the Palm formula and §2, initially for continuity sets, giving the marked Poisson limit for retained centers. This also proves convergence with the compact shape mark \(T\) itself, using the Hausdorff convergence above.

For completeness no large nuclei or dual vertices are missed. Choose the fixed \(C\) in the mesh estimate larger than \(12+4\sqrt d\). If \(p\in W_N\) has \(R_p>r\), the convexity of its Voronoi cell supplies a witness \(y\) with \(r<|y-p|<2r\) by traveling from \(p\) toward a farther point in its cell. Every Delaunay exceedance center in \(W_N\) is already a vacancy witness. On the no-pair event, a vacancy component containing any such witness cannot leave \(B(y,\eta r)\): an open connected subset of Euclidean space is path connected, so a first crossing would give a forbidden pair. It has a maximum in its compact closure, attained in the open component since its boundary has \(D=r\). This center belongs to \(W_N+B(0,4r)\).

The chance of an above-threshold maximum in that extended window failing retention is at most \(e^{-b}(\Pr\{\eta B\not\subset\operatorname{conv}(u_i)\}+\Pr\{E>M\})+o(1)\), by the Palm first moment (choose continuity values of \(\eta\)). After \(\eta\downarrow0\) and \(M\uparrow\infty\) this goes to zero. On the retained and no-pair event there is exactly one maximum in each relevant component. Distinct relevant retained centers cannot be within \(4r\) of one another, by separation and the mesh bound. All nuclei marked at a center lie within \(2r\) of it, so no nucleus is counted twice. The width-\(4r\) boundary strip on both sides of \(W_N\) hosts no above-threshold maximum with probability tending to one, by its \(o(N)\) volume and the Palm intensity. Displacements from centers of both types of marked points are \(O(r)=o(N^{1/d})\); tightness of the mark counts for fixed cutoffs follows from the just-proved marked Poisson convergence. Removing cutoffs gives the stated joint process. Taking both point processes together uses the same component labels and makes their coupling explicit.

## 4. Free-center radius, planar identity, and mean checks

For the smallest-enclosing-ball convention, every exceedance simplex is among the finite list of circumsphere exceedances in §2. In the Palm limit the branch slopes at a positive roof vertex other than the anchor cannot contain 0 in their convex hull: otherwise their affine minimum is maximized at that point, yet the contact margin gives \(\min_i f_i(z)\le E-\eta|z|\) with equality at \(z=0\). The origin is not on the boundary of the convex hull of any \(d+1\) of the finite list of directions, almost surely (any at most \(d\) are linearly independent). For such a nonanchor tuple, a strict separating direction permits a ball of radius strictly below one containing its unit directions: move the unit-ball center a small distance along that direction. By continuity of the smallest enclosing radius, the corresponding actual tuple therefore has smallest enclosing radius \(<r\) for all sufficiently large \(r\), since its rescaled circumsphere radius divided by \(r\) tends to one. The anchor tuple, in contrast, has smallest enclosing radius exactly \(R\): a convex combination of the contact displacements is 0, so the weighted average of their squared distances from any other center is at least \(R^2\). Thus the extra mark is eventually one, and §3 applies to all three processes. It also makes no asymptotic difference whether these simplices are located at their free-ball centers or their circumsphere centers. Indeed, let a free-ball center \(z\) be in \(W_N\), with radius above \(r\); let \(y,\rho\) be the simplex’s circumsphere center and radius. The free-ball center lies in the simplex and hence \(|z-y|\le\rho\). Move from \(z\) toward \(y\) by \(\min(2r,|z-y|)\), reaching \(y'\). The segment from \(y'\) to \(y\) lies in \(B(y,\rho-r)\subset\{D>r\}\). The absence of paired vacancies near \(W_N\) forces its length below \(\eta r\) (otherwise take only the first \(\eta r\) of the segment), so \(y\) lies in the extended window considered in §3. Conversely for retained centers the displacement is at most \(\rho=O(r)\), and the same boundary-strip argument transfers the two locations.

Almost surely the roof has one base facet and \(F(T)\) inclined facets. Every roof vertex away from the base is simple by the no-\((d+2)\)-tie argument, and at the base at most \(d\) side constraints are active, by the zero-height nullity. For \(d=2\), Euler and simplicity give \(2(F(T)+1)-4\) vertices in total; exactly \(F(T)\) are on the base, so \(G(T)=F(T)-2\). Thus an entire planar Delaunay large-circumradius cluster is two atoms smaller than its coupled Voronoi cluster.

The stationary hyperplane cell has \(\mathbb EF(T)=2d\): with a generic linear objective, each tessellation vertex is the unique maximizer for one full cell and for one facet in each of the \(d\) hyperplanes through it. Their intensities are therefore in ratio \(d:1\); each facet borders two cells. Similarly \(\mathbb EG(T)\) is the determinant integral defining \(a_d\) **without** the interior indicator, divided by that same integral **with** the indicator. Indeed the hyperplane Mecke change of coordinates above counts every positive-height roof vertex by the center \(x\) of its empty ball tangent to the \(d+1\) hyperplanes, with \(E>0\); the interior indicator selects exactly the incenter, one per cell. All such ball centers are interior to their unique tessellation cell; the ratio of stationary intensities is the Palm mean. These give the earlier extremal-index values, but here the full laws and the joint coupling are specified.