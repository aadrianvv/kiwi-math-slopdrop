# The grade of saturatedness of hyperbolic \(\{p,3\}\) is linear in \(p\)

**Research proof draft, 18 December 2026.** For the packing by open face-incircles of the regular \(\{p,3\}\) tiling of the curvature \(-1\) hyperbolic plane, the grade of saturatedness \(g_p\) satisfies
\[
 0<\liminf_{p\to\infty}\frac{g_p}{p}
 \ \le\ \limsup_{p\to\infty}\frac{g_p}{p}\ \le\ \frac3{\pi^2}.
\]
In particular \(g_p=\Theta(p)\), and so is the order of solidity by the previously known identity \(k_p=g_p-2\) for \(p\ge8\). This establishes the asymptotic order, not the exact grade or a limiting constant.

**Historical scope.** The grade and its connection with solidity are from [L. Fejes Tóth, “Solid packing of circles in the hyperbolic plane,” Studia Sci. Math. Hungar. 15 (1980), 299–302, especially the order-of-magnitude question on p. 302](https://real-j.mtak.hu/5481/1/StudScientMath_15.pdf#page=306), summarized by the original author and coauthors in [Fejes Tóth–Fejes Tóth–Kuperberg, §3, p. 5](https://arxiv.org/pdf/2202.10797#page=5), which states \(k_p=g_p-2\) and divergence. Fejes Tóth's earlier [1968 paper, §2, p. 401](https://real-j.mtak.hu/5454/7/StudScientMath_04.pdf#page=31) uses open discs for packing; we keep this convention and do not count tangencies. [Goel, Nov. 2026, “Open directions” (2), p. 15](https://hexagonmath.org/pdf/2611.01144v1#page=15) explicitly identifies both the exact grade and its rigorous asymptotic order as unresolved and discusses the earlier heuristic square-root lower estimate. His separate \(p=7\) theorem concerns strong solidity and its exact numerical grade, not this asymptotic. The argument below is independent of his near-vacancy arguments.

## 1. Geometry and a uniform thick-part estimate

Let \(P\) be a tile, \(c\) its center, \(r=r_p\) the inradius, \(R=R_p\) the circumradius and \(\alpha=\pi/p\). The right triangle made by center, side midpoint and endpoint gives
\[
 \cosh r=\frac1{2\sin\alpha},\qquad
 \cosh R=\frac{\cot\alpha}{\sqrt3}.
\]
Hence \(e^r\asymp p\), \(R<r+1\) (use \(\cosh R/\cosh r\le 2/\sqrt3<\cosh1\)), and \(\sinh R\le \cot\alpha/\sqrt3\le p/(\pi\sqrt3)\). Write \(\mathcal L_p\) for the tile centers and \(N_p(x)=\#\{c\in\mathcal L_p:d(x,c)<2r\}\). Two open radius-\(r\) discs intersect exactly at these strict distances, so \(g_p=\inf_{x\notin\mathcal L_p}N_p(x)\). The open radius-\(r\) discs centered at \(\mathcal L_p\) are disjoint.

Call a point thick if it lies outside all open discs of radius \(r-1\) about \(\mathcal L_p\); assume \(p\) sufficiently large that \(r>8\). A thick \(y\) lies in a closed tile \(P\) with \(r-1\le \rho=d(c,y)\le R\). For the upper bound use convexity of the circumdisc and the fact that it contains every vertex. Some vertex \(o\) of \(P\) makes angle at most \(\pi/p\) with the radial direction to \(y\). The hyperbolic law of cosines gives
\[
 \cosh d(y,o)=\cosh(R-\rho)+\sinh R\,\sinh\rho\,(1-\cos\angle yco)
 \le \cosh 2+\tfrac16<\cosh 3.
\]
Thus every thick point is within distance 3 of a tiling vertex, uniformly in \(p\).

## 2. The annulus, and why it gives linearly many distinct centers

Take \(x\notin\mathcal L_p\) first with \(d(x,\mathcal L_p)>6\). For every \(\rho\in[r-6,r-5]\), the circumference of the circle of radius \(\rho\) about \(x\) cannot be entirely contained in a radius-\(r\) packing disc: if its center is at distance \(d\) from \(x\), the farthest point on that circle is at distance \(d+\rho>r\). For a fixed such center at distance \(d>0\), the part of the circle in the open disc of radius \(a\), when nonempty and not full, is the angular interval of half-width \(\theta_a\) about its direction, with
\[
 \sin^2(\theta_a/2)=\frac{\cosh a-\cosh(d-\rho)}{2\sinh d\,\sinh\rho}.
\]
If the shrunken disc \(a=r-1\) meets the circle, the ratio of the right-hand sides for \(r-1\) and \(r\) is at most \(q_r=\cosh(r-1)/\cosh r\le 2/e<1\). By convexity of \(\arcsin\) on \([0,1]\) and its vanishing at zero, \(\theta_{r-1}\le\sqrt{q_r}\,\theta_r\). The statement is also immediate for an empty shrunken cap. Because the original open discs are disjoint, the sum of their angular lengths on any such circle is at most \(2\pi\). Consequently the thick set occupies angular measure at least \(2\pi(1-\sqrt{2/e})\) on each circle of this annulus. The polar area element \(\sinh\rho\,d\rho\,d\theta\) shows the thick part of the annulus has area
\[
 \ge 2\pi(1-\sqrt{2/e})\int_{r-6}^{r-5}\sinh\rho\,d\rho \ \gg\ e^r.
\]

Cover this thick part by the radius-3 discs at the tiling vertices supplied in §1. These vertices \(o\) all satisfy \(d(x,o)<r-2\), so there are \(\gg e^r\) distinct vertices by the area bound (a radius-3 disc has fixed area). For each such \(o\), the three incident tiles have three distinct centers within \(d(x,o)+R<2r\) of \(x\). Join centers of adjacent tiles by the geodesic through their common side midpoint: each half lies in its own tile and distinct center-to-midpoint halves are disjoint away from their common center. This is the planar dual triangulation. The three centers around \(o\) bound one of its triangular faces, and different tiling vertices give different faces. Indeed the three side crossings bordering \(o\), together with the three center-to-\(o\) segments, tile the interior of that dual triangle by the six corresponding right triangles. In the finite simple planar graph formed by the selected triangular faces each edge belongs to at most two of them. Thus if there are \(F\) selected faces, \(E\) edges and \(V\) distinct centers, \(3F\le 2E\le6V-12\) (unless \(F=0\), which is already ruled out). In particular \(N_p(x)\ge V\ge F/2\gg e^r\asymp p\).

For the complementary case choose a tile center \(c\) at distance \(0<\ell\le6\) from \(x\). The \(p\) centers \(c_j\) of side neighbors are equally spaced in direction at \(c\) and are all at distance \(2r\). If \(\eta\) is the angle between \(cx\) and \(cc_j\), the law of cosines gives
\[
 d(x,c_j)<2r \quad\Longleftrightarrow\quad
 \cos\eta>\tanh(\ell/2)\coth(2r).
\]
For all sufficiently large \(p\) the right-hand threshold is uniformly bounded by a fixed number \(s<1\), since \(\ell\le6\) and \(\tanh3<1\). A fixed positive fraction of the \(p\) directions lies in the strictly admissible arc. This proves the lower bound for every off-lattice \(x\), including all tile edges and vertices.

## 3. A volume-average upper bound

For any chosen tile \(P_0\) with center \(c_0\), the mean of \(N_p(x)\) over \(P_0\) is
\[
 \frac{|B(c_0,2r)|}{|P_0|}=\frac{6(\cosh(2r)-1)}{p-6}=(3/\pi^2+o(1))\,p.
\]
To see the first equality, sum \(|P_0\cap B(gc_0,2r)|\) over all symmetries \(g\) of the tiling. Applying \(g^{-1}\) changes the sum to \(\sum_g|g^{-1}P_0\cap B(c_0,2r)|\). Each packing center on the first side and each tile on the second is repeated the same finite number of times, the size of the tile stabilizer. Tiles partition area, so cancellation gives the equality. The formulas for the areas are the disk area \(2\pi(\cosh(2r)-1)\) and the polygon angle deficit \((p-2)\pi-p(2\pi/3)=\pi(p-6)/3\). Tile centers form a null set, so the infimum over off-center points is at most this mean. The same averaging argument ignores tangencies only on a null set; the lower bounds previously proved hold with the strict convention everywhere.