# Ordinary unweighted Voronoi mosaics above the Domokos–Lángi band

For every \(d\ge3\), there is a rational periodic **unweighted** Euclidean Voronoi mosaic whose harmonic degree is
\[
             \bar h=\frac{93}{92}\,2^{d-1}>2^{d-1}.
\]
Its ordinary Delaunay dual has the same value. In \(d=3\) the per-period count triples \((V,C,I)\) of vertices, cells, and vertex–cell incidences are \((16,7,93)\) for Voronoi and \((7,16,93)\) for Delaunay.

**Scope and priority.** [Domokos–Lángi, *On some average properties of convex mosaics*, Conjecture 1](https://arxiv.org/pdf/1905.00721#page=4), proposes \(\bar h\le2^{d-1}\) for normal face-to-face convex mosaics (as well as a lower bound). The broad upper clause already has the [October 5, 2026 *Rational Laguerre counterexamples* construction](https://evidencepress.org/releases/rational-laguerre-mosaics/), which obtains \(468/115>4\) and reports much larger values for generally weighted/liftable mosaics. That work explicitly does not claim an ordinary unweighted Voronoi counterexample. Here no power weights are assigned to the spatial sites: the two planar weight patterns in the proof are **actual squared vertical distances** to the layers of an ordinary three-dimensional point set. No improvement on the unrestricted harmonic-degree range, lower bound, or optimum is claimed. Targeted searches for an ordinary Voronoi example found the cited weighted antecedent, not this subclass result.

## 1. A four-orbit planar Delaunay seed

Take the periodic set
\[
           P=\mathbb Z^2+\{(0,0),(1/10,0),(0,1/10),(-1/10,-1/10)\}.
\]
Its ordinary Delaunay mosaic has eight strict triangle orbits and hence areas summing to one per period. The site in \(\mathbb Z^2\) has degree three. Here is a compact integer certificate. Scale planar coordinates by ten and write \(p_0=(0,0),p_1=(1,0),p_2=(0,1),p_3=(-1,-1)\); the notation \(i_{ab}\) means \(p_i+10(a,b)\). For each row the circle center in scaled coordinates is \((A/D,B/D)\), its numerator squared radius is \(J\), the doubled scaled triangle area is \(S\), and \(m>0\) is the smallest positive numerator squared-distance gap among the tested sites:
\[
\begin{array}{c|rrr|r|r|r}
 \text{vertices}& A&B&D&J&S&m\\ \hline
 0_{00},1_{00},2_{00}&1&1&2&2&1&16\\
 0_{01},1_{01},3_{01}&1&17&2&10&1&16\\
 1_{01},2_{00},3_{01}&71&181&34&26650&17&3672\\
 1_{01},2_{00},3_{11}&649&739&146&772850&73&26280\\
 1_{00},2_{00},3_{11}&161&161&34&42050&17&6120\\
 1_{00},2_{10},3_{11}&739&649&146&772850&73&26280\\
 1_{00},2_{10},3_{10}&181&71&34&26650&17&3672\\
 0_{10},2_{10},3_{10}&17&1&2&10&1&16
\end{array}
\]
To reproduce the certificate, in each row compute
\((A-Du)^2+(B-Dv)^2-J\) over the 36 sites \((u,v)=p_i+10(a,b)\) with \(a,b\in\{-1,0,1\}\). The three displayed zeros are the only zeros, there are no negatives, and the next value is the displayed \(m\). Indeed any site outside the tested set has a coordinate at distance at least \(9\) from the circle center, whose coordinates are in \([0,10)^2\); all displayed squared radii are at most \(50\), so those outside sites strictly miss the disks. Their *physical* squared-distance gaps likewise exceed \(1/100\), as do those of the tested positive values \(m/(100D^2)\). The area column sums to \(200\), which is unit physical area. Strict empty disks certify that all eight triangles and their translates are Delaunay cells, so their interiors cannot overlap. Their areas in the translation quotient sum to its area; since the tiling is locally finite, no other full-dimensional Delaunay cell remains. Exactly three displayed triangle orbits contain an integer site and each contains just one, so each integer site belongs to exactly three triangles.

## 2. Two layers of actual empty spheres

Put \(h=10^{-3}\). On the planar sites set \(f(p)=0\) if \(p\in\mathbb Z^2\), and \(f(p)=h/2\) otherwise. Extend \(f\) affinely over each base Delaunay triangle; the extensions agree on all shared edges. Form the spatial set
\[
              \mathcal S=\{(p,\,2kh+f(p)),\ (p,\,2kh-f(p)):
                                   p\in P,\ k\in\mathbb Z\}.
\]
Coincident listed points are just one site. Every spatial point has the same ordinary Euclidean weight, zero. For each triangle \(Q\) and \(k\in\mathbb Z\) the following two convex polytopes are its proposed 3D Delaunay cells:
\[
\begin{split}
 A_{Q,k}&=\{(x,z):\,x\in Q,\ 2kh-f(x)\le z\le 2kh+f(x)\},\\
 B_{Q,k}&=\{(x,z):\,x\in Q,\ 2kh+f(x)\le z\le 2(k+1)h-f(x)\}.
\end{split}                                                        \tag{2}
\]
Both have nonempty interior because \(f\) is positive in the interior of every triangle and \(f\le h/2\). Their vertices are the listed lower and upper points above each triangle vertex, counting a coincident pair once. This follows either from affine interpolation of the two bounds or by taking their convex hull: use the barycentric coordinates of \(x\) and the same vertical interpolation parameter in each of the three columns. Each distinct column endpoint is extreme since its projection is an extreme point of \(Q\) and it is an endpoint in that column.

For a proposed sphere center \((c,2kh)\) in the \(A\) layer, the minimum squared distance to \(\mathcal S\) in column \(p\) is \(|p-c|^2+f(p)^2\), attained at just its two proposed endpoints, or the single endpoint if they coincide. For the \(B\) layer centered at z-coordinate \((2k+1)h\), the minimum is \(|p-c|^2+(h-f(p))^2\), with just its two proposed endpoints as minimizers in that column. Thus it suffices to show that both corresponding planar weighted comparisons keep the three sites of \(Q\) at equal weighted squared distance and all other sites strictly farther.

In each pattern subtract the common constant \(h^2/4\) from all addends. Then only integer sites have a nonzero addend, either \(-h^2/4\) in the first pattern or \(3h^2/4\) in the second. For a triangle containing no integer site, keep its old circle center; the physical squared-distance margin \(>1/100\) from §1 is greater than the perturbation. For a triangle with integer vertex \(p\), hold equality of the three adjusted squared distances by moving the planar center by \(\Delta c\). This is a linear solve: for each other triangle vertex \(p'\),
\[
                  2\Delta c\cdot(p'-p)=w(p')-w(p),
\]
where \(w\) is the changed addend. These differences \(p'-p\) are two of \((1/10,0),(0,1/10),(-1/10,-1/10)\). Directly solving each of the three pairs of coordinate equations gives \(|\Delta c|<12 h^2\). For any other site within physical distance \(2\) of the old planar center, the change in its gap relative to \(p\) is at most \(2|\Delta c|(2+1/\sqrt2)+h^2<66h^2<1/100\); the radius to \(p\) was at most \(1/\sqrt2\) from the table. Any other site farther than \(2\) remains strictly farther since the center moved by less than \(12h^2\), the radius to \(p\) is at most \(1/\sqrt2+12h^2\), and absolute addend differences are at most \(h^2\). Both weighted comparisons are therefore strict off the intended triple, and each actual 3D sphere is empty with exactly the proposed vertices on it.

The polytopes in (2) already tile space: their footprints are the planar triangles and, over each point, successive heights are the displayed adjacent intervals. Each is an actual full-dimensional ordinary Delaunay cell by the strict empty-sphere verification, and they cover, so there is no further full-dimensional cell. In particular face-to-face intersection is automatic for this ordinary Delaunay tessellation. The spatial set is periodic and Delone, and there are only finitely many cell shapes up to the period translations; both Delaunay and Voronoi mosaics are normal.

## 3. Exact densities and all dimensions

Per horizontal unit square and vertical period \(2h\), the three noninteger site orbits each give two spatial site orbits, and the integer orbit gives one. Thus \(V=7\). There are \(2\cdot8=16\) Delaunay cells. All \(B\) cells have six vertices, and the \(A\) cells have six except for the three triangle orbits incident to an integer site, where exactly one column collapses and there are five vertices. Hence \(I=16\cdot6-3=93\). For a periodic mosaic \(\bar v=I/C,\ \bar n=I/V\), giving \(\bar h=I/(V+C)=93/23>4\). Ordinary Voronoi–Delaunay duality interchanges \(V,C\) and preserves \(I\) (each ordinary sphere's center is a Voronoi vertex, incident with exactly the cells of its sites). It therefore gives the same harmonic degree for the ordinary Voronoi mosaic.

For higher \(d\) take the spatial point set \(\mathcal S\times\mathbb Z^{d-3}\) with the standard Euclidean product metric and no weights. Squared distances add, so the ordinary Voronoi cells are exactly the corresponding products of Voronoi cells of the factors. One interval factor leaves \(V,C\) per fundamental period unchanged and doubles \(I\). Repeating gives \((93/23)2^{d-3}=(93/92)2^{d-1}\), as claimed.
