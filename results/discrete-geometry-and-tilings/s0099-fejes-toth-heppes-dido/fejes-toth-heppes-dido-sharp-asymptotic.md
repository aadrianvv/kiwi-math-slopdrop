# Exact leading enclosed area for translates of every planar convex body

Let \(K\) be any convex body in \(\mathbb R^2\), \(D=K-K\), and \(H_n(K)\) the supremum, over \(n\) translates of \(K\), of the **total** area of all bounded components of the complement of their union. There is an absolute constant \(C\) such that for every \(n\ge 1\),
\[
\left|H_n(K)-\frac{n^2}{4|D^\circ|}\right|\le Cn|K|.
\tag{1}
\]
Here \({}^\circ\) is the origin polar and area is denoted by \(|\cdot|\). Bodies may overlap; tangencies and nonsmooth bodies are allowed. In particular
\[
\sup_{|K|=1} H_n(K)=\frac{n^2}{6}+O(n).
\tag{2}
\]
For any fixed shape the normalized leading coefficient is at most \(1/6\), with equality exactly for triangles. Varying shapes with normalized enclosed areas divided by \(n^2\) tending to \(1/6\) must approach the class of triangles up to affine normalization.

**Primary problem.** Fejes Tóth and Heppes, *Regions enclosed by convex domains*, Studia Sci. Math. Hungar. **1** (1966), 413–417, [archive, PDF pages 421–425](https://real-j.mtak.hu/5451/1/StudScientMath_01.pdf#page=421). The original p.413 explicitly defines the enclosures as not necessarily connected and permits overlap. Its \(A_n\) is exactly the supremum in (2), and pp.416–417 give a triangular lower bound \(\lfloor n(n-3)/6\rfloor+1\), proved optimal for \(n=3,4\) and conjectured for every \(n>4\). This proves the sharp leading term of their conjecture, **not the exact finite formula**. The uniform body-dependent formula (1) goes beyond the universal leading term. Croft–Falconer–Guy *Unsolved Problems in Geometry* (1991), A20 p.31, repeats the finite conjecture.

## 1. A planar comparison graph for enclosing bodies

For the upper bound assume initially that \(K\) is polygonal with \(0\in\operatorname{int}K\). Write its gauge as \(\gamma(x)=\max_a \ell_a(x)\), with distinct, nonzero linear forms. Sites \(t_i\) are initially generic: \(\ell_a(t_i-t_j)\ne0\) for \(i\ne j\), and no three functions \(f_i(x)=\gamma(x-t_i)\), \(f_j,f_k\) tie along an interval. The latter condition excludes only finitely many further proper linear subspaces of tuples of sites. To see this, fix active forms \(a,b,c\); any equality between equal forms is already forbidden, and equality of three distinct affine expressions gives two equations in \(x\). Independent normals give at most one point. In the dependent case a nontrivial linear relation on the two right sides imposes a proper linear condition on the independently variable sites (one of the coefficients of a site appearing only in one right side is nonzero). Thus the exceptional triple-tie set in the plane is finite for generic sites.

For \(R>1\) put
\[
{\cal U}_R=\bigcup_i(t_i+R\operatorname{int}K),\qquad
C_i=\{x:f_i(x)\le R,\ f_i(x)\le f_j(x)\ \text{for all }j\}.
\]
These are the restricted Voronoi cells for the asymmetric gauge, in the general tradition of [Chew–Drysdale, *Voronoi Diagrams Based on Convex Distance Functions*, SoCG 1985](https://digitalcommons.dartmouth.edu/cs_tr/31/). We give a direct finite construction. The open radial segment from \(t_i\) to any other \(x\in C_i\) lies in the strict nearest-site region of \(i\) and in \({\cal U}_R\). Indeed for \(y=t_i+s(x-t_i)\), \(0<s<1\), homogeneity and the triangle inequality give
\[
f_i(y)=s f_i(x),\qquad f_j(y)\ge f_j(x)-(1-s)f_i(x)\ge f_i(y).
\]
In case of equality, \(f_j(x)=f_i(x)\) and equality holds in the triangle inequality for \(x-t_j=(x-y)+(y-t_j)\). Any maximizing form for \(x-t_j\) then maximizes both summands. Since \(x-y\) is a positive multiple of \(x-t_i\), this gives \(\ell_a(x-t_j)=\ell_a(x-t_i)\), a forbidden tie. Also \(f_i(y)<R\). The sites are distinct and each site itself is strict closest to itself.

All comparison loci are piecewise linear. Use the finite arrangement of the equalities between the affine pieces of the \(f_i\), and the equalities between a piece and \(R\), to cut the nearest-site ties below level \(R\) into open segments. Arrangement crossings and triple ties are excluded from their interiors. For each open segment on which \(i,j\) are the unique two nearest sites, choose one point \(q\), and draw the edge \(t_i\to q\to t_j\) in two straight segments. We obtain an embedded finite planar multigraph \(G_R\) with the sites as vertices. All edge interiors are in \({\cal U}_R\). The open spokes lie in disjoint strict cells for different sites, and at one site the spokes to different boundary points have distinct rays: by the strict radial property a nearer boundary point on the very same ray could not be a tie. The only actual intersections are therefore the intended common vertices. Parallel edges are allowed. Moreover each underlying site-to-site displacement is in \(R D\), because the chosen \(q\) belongs to both translated copies of \(R K\).

Let \({\cal U}=\bigcup_i(t_i+K)\) use the original *closed* bodies. Every point \(p\) of a bounded complementary component of \({\cal U}\) that is outside \(\bigcup_i(t_i+RK)\) has nonzero winding for some closed walk of \(G_R\). First there is such a polygonal loop in \({\cal U}_R\), as follows. This open set contains the compact \({\cal U}\); choose a fine square grid, with \(p\) strictly inside a grid square, so the union of closed squares meeting \({\cal U}\) lies in \({\cal U}_R\) and misses the square containing \(p\). The side-connected group of remaining squares containing that square is finite: otherwise a chain of free squares would take \(p\) beyond the bounded component without meeting \({\cal U}\). The oriented sum of the boundary edges of its squares is a polygonal one-cycle, of winding one about \(p\), supported on sides adjacent to squares meeting \({\cal U}\). It decomposes into closed polygonal walks, one with nonzero winding, inside \({\cal U}_R\).

Perturb that loop slightly within \({\cal U}_R\) to avoid the finitely many comparison-arrangement vertices and triple ties and to cross tie segments transversely. On each excursion inside one restricted cell, route the path instead through its site; straight radial contraction gives the homotopy within the cell and \({\cal U}_R\), keeping crossing points fixed. Each crossing point now slides along its open tie segment to the chosen representative \(q\), continuously using the two radial spokes; the tie has \(f_i=f_j<R\) throughout. This yields the claimed graph walk with unchanged winding about \(p\).

Each such walk splits into site-simple cycles, including digons if there are parallel edges, with edge backtracks discarded. A point of nonzero winding must lie inside the Jordan curve of at least one of the cycles. Every simple cycle is contained in a cyclic block of \(G_R\). The exterior boundary of a cyclic block in a planar embedding is itself a simple cycle: for a 2-connected plane graph a repeated vertex in a face boundary would be a cut vertex, and the parallel-edge two-site block has the two extreme edges as a digon. Thus every bounded region of a cycle is contained in the filled region of its block's exterior boundary cycle. This argument treats different graph components independently and does not assume that one cycle encloses all the holes. Write \(m_B\ge2\) for the number of sites of a cyclic block \(B\). The exterior cycle uses at most \(m_B\) sites.

## 2. Anisotropic perimeter and the all-holes upper bound

Let \(J\) be rotation by \(\pi/2\) and \(W=J D^\circ\); in particular \(|W|=|D^\circ|\). For a convex polygon \(P\), its perimeter \(L_D(P)\) in the norm of unit ball \(D\) equals \(2V(P,W)\), where \(V\) is the usual planar mixed area. This follows edge by edge from \(h_W(\nu)=h_{D^\circ}(J^{-1}\nu)\), or differentiating area of \(P+\varepsilon W\). Consequently the planar mixed-area inequality gives
\[
|P|\le \frac{L_D(P)^2}{4|W|},\qquad L_D(W)=2|W|.
\tag{3}
\]
The inequalities also use the continuous convention of twice the norm length for a segment. The \(D\)-perimeter of the convex hull of the vertices of a closed polygonal walk is at most the \(D\)-length of the walk, even if the walk intersects itself. For a direct justification, the plane projection formula and symmetry of \(D^\circ\) express \(\|v\|_D=h_{D^\circ}(v)=\frac14\int|\langle v,u^\perp\rangle|\,dS_{D^\circ}(u)\), with \(S\) the boundary length measure on normals. In each projected direction the walk has total variation at least twice the hull width, whereas the convex boundary has exactly that variation.

For block \(B\) let \(P_B\) be the convex hull of the sites on its exterior boundary cycle. The site's chord walk along the cycle has \(D\)-length at most \(R m_B\), so \(L_D(P_B)\le Rm_B\). All actual exterior edges, including their bends, are in \(P_B+RK\), as each bend lies in a body of one of its two endpoint sites. The filled Jordan region is contained in the convex hull of the curve, and hence also in \(P_B+RK\).

To bound this inflation uniformly, work in John position \(B_2\subset K\subset2B_2\), by affine invariance (under a linear map both \(1/|D^\circ|\) and \(|K|\) multiply by its absolute determinant). Then \(2B_2\subset D\subset4B_2\), \(|K|\ge\pi\), and the ordinary perimeter of \(P_B\) is at most \(4Rm_B\). Euclidean Steiner expansion, also for a segment, gives
\[
|P_B+RK|\le |P_B+2RB_2|
\le \frac{R^2 m_B^2}{4|W|}+C R^2 m_B|K|.
\tag{4}
\]
The block-cut forest identity gives \(\sum_B(m_B-1)\le n-1\): including bridges as size-two blocks gives number of sites minus number of graph components; deleting bridges from the sum only lowers it. Thus \(\sum_B m_B\le2(n-1)\), and \(\sum_B m_B^2\le n^2\). For the latter, merge any two sizes \(a,b\ge2\) into \(a+b-1\), which preserves the sum of sizes minus one and increases the sum of squares. The empty block family accounts for no enclosure.

Sum (4) over the cyclic blocks. By Section 1 it bounds the total area of original bounded chambers outside \(\bigcup_i(t_i+RK)\). Every point of an original bounded chamber is eventually outside these finitely many inflated closed bodies as \(R\downarrow1\). Taking this limit yields the upper half of (1) for generic polygonal data.

For arbitrary \(K\), arbitrary sites, and all tangencies, take outer polygonal approximations \(K_j\supset K+\eta_j B_2\) converging to \(K\), and perturb each site less than \(\eta_j/2\) to be generic for \(K_j\). The new closed union contains the old one and converges to it in Hausdorff distance. Each point in an old bounded open chamber is eventually outside the new union, and remains in a bounded chamber because the new union contains the old one. Fatou's lemma on the whole union of old chambers and continuity of the two convex-body areas in (1) finish the upper bound, with the same absolute constant.

## 3. Matching lower bound, independently for every body

Use the same John normalization and \(W\) as above, now for arbitrary \(K\). We have \((1/4)B_2\subset W\subset (1/2)B_2\). Set \(t=n/(2|W|)\). The boundary of \(tW\) has \(D\)-length \(n\) by (3). Parametrize it positively by norm arc length and take sites at parameters \(0,1,\ldots,n-1\), cyclically. Consecutive site displacements have \(D\)-norm at most one, so neighboring translated copies of \(K\) meet. Join each pair through a common point to get a closed broken line in the union of the translates.

On every unit parameter interval, both the original boundary subarc and its replacement broken line lie within Euclidean distance \(4\) of the first site of the interval: the subarc has Euclidean length at most \(4\), and the bend in the first copy is within \(2\) of the site. Thus their line homotopy stays within distance \(8\) of the original boundary. If \(t>40\), every point of \((t-40)W\) has distance at least \(10\) from that boundary, by \(40W\supset10B_2\). Such a point is outside all copies and has unchanged winding one in the broken line, hence lies in a bounded component of the complement. This gives
\[
H_n(K)\ge (t-40)^2|W|=\frac{n^2}{4|W|}-40n+1600|W|.
\]
If \(t\le40\), the trivial nonnegative lower bound suffices after enlarging the same absolute error constant. Since \(|K|\ge\pi\), undoing the affine normalization proves (1).

## 4. Identify the universal coefficient

In dimension two the projection body has support function the perpendicular width, so \(\Pi K=J(K-K)\) up to the immaterial sign of a quarter turn and \(|(\Pi K)^\circ|=|D^\circ|\). [Zhang's sharp projection inequality, Geom. Dedicata 39 (1991), 213–222](https://doi.org/10.1007/BF00182294), gives \(|K|\,|(\Pi K)^\circ|\ge3/2\) with equality exactly for triangles (the constant is \(\binom42/2^2\)). Combining this with (1) proves (2) and identifies every fixed-shape equality case for the leading coefficient. For a sequence of varying near-optimal shapes, choose John normalizations \(B_2\subset K_j\subset 2B_2\). The uniform error in (1) forces the normalized affine product to tend to \(3/2\); Hausdorff compactness and continuity imply every subsequential limit is a triangle. Equivalently the distance to the class of triangles tends to zero in these normalizations.

**Priority scope.** The original 1966 paper obtains the optimal universal lower term from triangles and leaves the finite problem open past four copies. The 2002 Siegel Dido theorem concerns arrangements of line segments and does not bound enclosing regions of translated domains with a body-dependent constant. The classical chessboard theorem concerns periodic body lattices all of whose complementary components are bounded. Neither supplies (1); targeted searches under the authors, title, and translate-Dido terms did not locate an exact prior evaluation. No claim of the finite conjecture is made.
