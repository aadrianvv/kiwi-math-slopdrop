# An open family with three intrinsic farthest points: Zamfirescu's first conjecture

Research draft, not externally refereed.

**Theorem.** For every \(d\ge2\), there is a nonempty Hausdorff-open family of convex bodies \(P\subset\mathbb R^{d+1}\) such that, on the intrinsic metric of each \(\partial P\), some point has at least \(d+1\) distinct farthest points. In particular the conclusion holds on a nonempty relatively open family of smooth positively curved convex hypersurfaces.

For \(d=2\) this answers [Zamfirescu, *Extreme points of the distance function on convex surfaces*, Conjecture 1, p. 1405 (1998)](https://doi.org/10.1090/S0002-9947-98-02106-0) ([indexed full text](https://www.academia.edu/79821541/Extreme_points_of_the_distance_function_on_convex_surfaces)): the set of convex surfaces with some \(x\) admitting at least three farthest points is of second category in the Pompeiu–Hausdorff metric. In fact it has nonempty interior. This counts different **points**, not distinct shortest routes to a single farthest point; the latter is his Conjecture 2 (Steinhaus), which is not addressed here. Examples with many individual farthest points were already known: [Zamfirescu 1995, Examples after Theorem 4, pp. 319–320](https://doi.org/10.1002/mana.19951720122) gives farthest sets of arbitrary compact-line homeomorphism type, and [Rouyer–Sari 2012](https://doi.org/10.1515/advgeom.2011.030) realizes as many farthest points as polytope vertices. [Rouyer–Vîlcu, *Sets of tetrahedra, defined by maxima of distance functions*, Section 5 (preprint 2012)](https://arxiv.org/pdf/1207.3416#page=11) obtains relative interior for the three-farthest class **within tetrahedra**. The present result concerns stability against unrestricted convex-body perturbations and gives the same mechanism in higher dimensions.

## 1. A doubled Voronoi cell

Let \(Q\) be a finite set of nonzero sites in \(\mathbb R^d\) for which the Voronoi cell
\[
 K=\{y: |y|\le |y-q|\text{ for every }q\in Q\}
\]
is bounded. It is a convex polytope with \(0\) in its interior. Form its metric double \(D K\) by identifying the boundaries of two copies of \(K\). For \(x\in\operatorname{int}K\) in the top copy and \(y\in K\) in the bottom copy,
\[
 d_{D K}(x_+,y_-)=\min_{q\in Q}|q+R_q x-y|,\qquad
 R_q=I-2\frac{qq^\top}{|q|^2}.
 \tag{1}
\]
Indeed the distance in the double is the minimum of \(|x-z|+|z-y|\) over boundary hits \(z\in\partial K\), since every crossing path hits the boundary and the two straight segments realize the converse. At each boundary point \(z\) some site \(q\) is active. Reflection across the bisector \(L_q=\{z:z\cdot q=|q|^2/2\}\) sends \(x\) to \(q+R_qx\), so this sum is at least the right side of (1). Conversely choose a minimizing site and follow the segment from \(y\) to its reflected image of \(x\), which lies outside \(K\). At its first boundary hit \(z\), the halfspace for this site gives \(|x-z|\le|q+R_qx-z|\). The sum via \(z\) is at most the right side of (1). This proves the formula even when some site inequalities are redundant or \(y\) is on the seam. Within the top copy, distance is just Euclidean distance by projection to \(K\).

## 2. Isolated equal peaks with independent responses

Write \(e_1,\ldots,e_d\) for the coordinate frame. Choose distinct \(a_j\in[0,1/2)\), \(0\le j\le d\), with \(a_0=0\), and put \(c_j=a_j e_1\). The union \(W=\bigcup_{j=0}^d\overline B(c_j,1)\) lies in the strip \(|y\cdot e_2|\le1\). Its only centers of contained closed unit balls are \(c_0,\ldots,c_d\): such a center \(c\) must have \(c\cdot e_2=0\), and its upper contact \(c+e_2\) lies at strip height 1, where \(W\) contains only the points \(c_j+e_2\). Thus each point other than the \(c_j\) is within strict distance 1 of a site exterior to \(W\).

We choose finitely many sites on \(\partial W\) for the exact ties and finitely many strictly exterior sites for everything else. Let \(s=\min_{j\ne k}|a_j-a_k|>0\), and take \(0<t<s/4\). Use unit reference normals \(n_0=n_1=e_2\) and \(n_j=t e_1+\sqrt{1-t^2}\,e_j\) for \(2\le j\le d\). For each \(j\), let \(v_{j,1},\ldots,v_{j,d}\) be the unit vertices of a centered regular \((d-1)\)-simplex in \(n_j^\perp\). For a sufficiently small \(\eta>0\), take the \(d+1\) designated normals
\[
 u_{j,0}=-n_j,\qquad u_{j,i}=\cos\eta\,n_j+\sin\eta\,v_{j,i}\quad(1\le i\le d)
\]
and designated sites \(q_{j,i}=c_j+u_{j,i}\). The normals are affinely independent and their convex hull contains zero in its interior. Their positive balancing weights are
\[
 \lambda_{j,0}=\frac{\cos\eta}{1+\cos\eta},\qquad
 \lambda_{j,i}=\frac{1}{d(1+\cos\eta)}\quad(1\le i\le d).
 \tag{2}
\]
All the \(u_{j,i}\) have \(|u_{j,i}\cdot e_1|<s/2\) if \(\eta\) is small. Since \(|c_j+u-c_k|^2-1=(a_j-a_k)^2+2(a_j-a_k)u\cdot e_1>0\) for \(k\ne j\), each designated site is on its own unit sphere and strictly outside every other ball.

Add distant sites \(\pm M e_i\) (\(1\le i\le d\)) so \(K\) is confined to the fixed box \([-M/2,M/2]^d\). For now, take arbitrarily small disjoint closed balls \(B_j\) around the \(c_j\). In the box outside their interiors, finitely many open unit balls about strictly exterior sites cover the whole compact set, by the strip observation. Add these sites to \(Q\). At \(c_j\) only its designated sites attain the minimum in (1) with \(x=0\), and they give distance 1. Each \(c_j\) is interior to \(K\) since \(|c_j|<1\). We can ensure that \(B_j\subset\operatorname{int}K\) by initially taking all \(B_j\) inside \(\{|y|+|y-c_j|<1\}\), where every constructed site has distance at least \(1-|y-c_j|>|y|\). For \(y=c_j+z\) near the center the designated sites alone give
\[
 \min_i|u_{j,i}-z|=1-\max_i u_{j,i}\cdot z+O(|z|^2)\le1-\kappa |z|
 \tag{3}
\]
for some common \(\kappa>0\), because zero is interior to each normal hull. Choose the initial \(B_j\) small enough for (3) on them; this does not need to anticipate the later exterior sites. Consequently the bottom-sheet global maxima at \(x=0\) are exactly the \(d+1\) centers, and all top-sheet distances are strictly smaller than 1: there \(|y|\le\min_q|y-q|\le1\), and equality would make \(y\) a center of norm less than 1.

Vary the top source \(x=w\) in a small ball around zero. Define \(M_j(w)\) to be the largest distance from \(w_+\) in the bottom region \(B_j\). We calculate
\[
 M_j(w)=1+G_j^\eta\cdot w+O_\eta(|w|^2),\qquad
 G_j^\eta=\sum_i\lambda_{j,i}R_{q_{j,i}}u_{j,i}.
 \tag{4}
\]
To see this, (3) and Lipschitz dependence of distance on the source bound every optimizing \(z\) by \(2|w|/\kappa\): compare against \(z=0\), which gives at least \(1-|w|\). Thus for small \(w\) we are in the neighborhood where non-designated sites stay strictly slack, and Taylor expansion of (1) gives
\[
 1+\min_i\big((R_{q_{j,i}}u_{j,i})\cdot w-u_{j,i}\cdot z\big)
       +O((|w|+|z|)^2).
\]
The maximum over \(z\in\mathbb R^d\) of the minimum of the displayed affine functions is exactly \(G_j^\eta\cdot w\). The balancing weights give the upper bound, and all \(d+1\) affine expressions can be equalized by solving their invertible affine interpolation system in \(z\) and the common value. Its solution is \(O_\eta(|w|)\), so it is a feasible choice inside \(B_j\) for small \(w\). This proves (4) without assuming differentiability of the regional maximizer.

Here \(G_0^\eta=0\) since \(q_{0,i}=u_{0,i}\) and therefore \(R_{q_{0,i}}u_{0,i}=-u_{0,i}\). As \(\eta\downarrow0\), \(G_j^\eta\) approaches
\[
 G(c_j,n_j)=\tfrac12\big(R_{c_j+n_j}n_j+R_{c_j-n_j}(-n_j)\big).
 \tag{5}
\]
For \(j=1\), \(c_1\perp n_1\) and this equals \(-2c_1/(1+a_1^2)\), a nonzero \(e_1\) multiple. For \(2\le j\le d\), it is in \(\operatorname{span}(e_1,e_j)\) and its \(e_j\) component is
\[
 \frac{2(a_jt)(1-a_j^2)\sqrt{1-t^2}}{(1+a_j^2)^2-4(a_jt)^2}\ne0.
 \tag{6}
\]
Indeed the \(e_j\) component of \(R_{c+n}n\) for \(c=a e_1\) is \(-(1-a^2)n\cdot e_j/(1+a^2+2a\,n\cdot e_1)\); average this with the formula for \(-n\). The vectors in (5) for \(1\le j\le d\) are linearly independent by their displayed triangular form. Fix \(\eta>0\) small enough that all the preceding conditions hold and the same is true for \(G_1^\eta,\ldots,G_d^\eta\).

## 3. The degree obstruction and unrestricted stability

By compactness there is a positive gap at \(w=0\) between the center value 1 and the maximum outside the interiors of the regions \(B_j\) on the bottom and on the whole top. Shrink a source ball \(\{|w|\le r\}\subset\operatorname{int}K\) so this gap persists between the regional values and the outside, uniformly in \(w\). In addition by (4) we may take \(r>0\) so small that the continuous map
\[
 \Phi(w)=(M_j(w)-M_0(w))_{j=1}^d
\]
on the boundary of this source ball differs from its invertible linear part \((G_j^\eta\cdot w)_{j=1}^d\) by less than half the minimum norm of that linear part over the boundary. Its degree around zero is nonzero. This forces a source at which all \(d+1\) regional maxima are equal, and hence they are global maxima. The two ingredients, the gap and the degree on this boundary, persist under uniformly small changes in the relevant distance functions.

To obtain a full-dimensional witness, first use a thin prism \(P_\epsilon=K\times[-\epsilon,\epsilon]\). Keep the same labels \(w\) on the top and the same separate regions \(B_j\) on the bottom. Their cross-sheet distances differ from the double distances by at most \(2\epsilon\): the shortest double route via a boundary point can be followed on the prism with one vertical segment of length \(2\epsilon\), and collapsing each vertical segment on the lateral boundary to the corresponding seam point gives the reverse inequality. Top distances are unchanged, and all lateral points are within \(2\epsilon\) of the top edge at the same projection. The gap and nonzero degree thus persist for the actual prism when \(\epsilon>0\) is sufficiently small.

We now vary the full-dimensional prism among **all** convex bodies in \(\mathbb R^{d+1}\), transporting the source ball and bottom regions by the radial correspondence from the common interior origin. For clarity, intrinsic distances between radially corresponding points of the boundaries converge uniformly under Hausdorff convergence to a full-dimensional body. One elementary verification is as follows. If \(r_0 B\subset P\subset R_0 B\), with the origin interior, and \(P'\) is close to \(P\), then \((1-\delta)P\subset P'\subset(1+\delta)P\) with \(\delta\to0\), by the support inequalities. All involved boundaries have a uniform estimate \(d_{\partial C}(x,y)\le C_0|x-y|\): the radial distance functions on the unit sphere have a common Lipschitz bound, because their reciprocals are gauges with a fixed lower inradius bound, and one can join radial directions by the shorter spherical arc. The radial correspondences between \(P\), \(P'\) and the homothetic outer and inner bodies move points by \(O(\delta)\). Nearest-point projection from the boundary of an outer convex body to a nested inner body is Euclidean 1-Lipschitz, goes to the inner boundary, and so is nonexpanding on intrinsic distances. Apply this from \((1+\delta)P\) to \(P'\) for the upper comparison, and from \(P'\) to \((1-\delta)P\) for the lower comparison. The projected points differ from the respective radial correspondents by \(O(\delta)\) (use the radial correspondent as a competitor for nearest-point projection), so the uniform chord-to-intrinsic estimate gives uniform additive \(O(\delta)\) error on top of the scalings. This proves the asserted convergence.

The gap and degree therefore hold throughout a Hausdorff neighborhood of the prism. At a zero of the perturbed \(\Phi\), compactness of the regions gives \(d+1\) different farthest points, one in each disjoint transported region. Because the space of full-dimensional convex bodies is Baire in its Hausdorff topology, for \(d=2\) this proves the asserted second-category statement. One may equivalently use the topology of the boundaries here: for nondegenerate convex bodies Hausdorff convergence of bodies and of boundaries give the same topology. Finally smooth positively curved bodies are Hausdorff dense, for example by smooth support-function averaging and adding a small round ball. Hence the same neighborhood has nonempty intersection with that class. No openness claim is made about the entire set of bodies possessing such source points.