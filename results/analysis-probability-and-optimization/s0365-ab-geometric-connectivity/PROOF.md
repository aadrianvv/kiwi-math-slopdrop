# Sharp connectivity scales of AB geometric graphs on all tori and cubes

[Penrose, *Continuum AB percolation and AB random geometric graphs* (2014), Theorem 1.2 and Remark 1](https://arxiv.org/pdf/1405.2717#page=4) proves the planar Euclidean cube law and explicitly leaves its proposed all-dimensional torus extension unchecked. We prove that extension and the higher-dimensional cube law, where the boundary contributes a different constant. The graph in the statement is Penrose's one-type projection, not connectivity of the full bipartite graph which would also require every \(B\)-vertex to participate.

## Statement

Couple the Poisson processes \(A_n,B_{\tau n}\), \(\tau>0\), on the unit torus or Euclidean unit cube by two independent nested space-time Poisson processes (equivalently the nested Poisson sample coupling in Penrose §1). On \(A_n\), join two vertices if some point of \(B_{\tau n}\) is at distance at most \(r\) of both. Write \(\rho_n(\tau)\) for its connectivity threshold in \(r\). For all \(d\ge2\), with \(v_d\) the unit ball volume,
\[
 \frac{n v_d\,\rho_n(\tau)^d}{\log n}
 \longrightarrow
 \begin{cases}
  \max\{\tau^{-1},2^{-d}\}, & \mathbb T^d,\\[2mm]
  \displaystyle\frac{2^{d-1}}{d}\max\{\tau^{-1},2^{-d}\}, & [0,1]^d ,
 \end{cases}
 \quad\text{almost surely}.                                         \tag{1}
\]
The two constants agree at \(d=2\). The lower scale \(\tau^{-1}\) in the torus was already obtained by [Iyer–Yogeswaran 2012, Theorem 3.1](https://arxiv.org/abs/0904.0223), in consistently converted radius notation. The usual one-type isolation obstruction at distance \(2r\) also gives the other lower mechanism. The proof below treats both and extends Penrose's half-ball void method to the relevant half-orthants. The new large-component step works by finite bad boxes and does not assume connectedness of a separating surface on the torus or in higher dimensions.

## 1. From arbitrarily shaped components to bounded boxes

For a fixed proposed normalized constant \(\alpha>0\) let
\(r_n=(\alpha\log n/(n v_d))^{1/d}\). Choose a geometric sequence \(N_j=\lceil(1+\eta)^j\rceil\) with \(\eta>0\) small. On the interval \(N_j\le n<N_{j+1}\), put \(R=r_{N_{j+1}}\), and tile the domain by a regular coordinate grid of width \(h=1/\lceil1/(\varepsilon R)\rceil\), so \(\varepsilon R/2\le h\le\varepsilon R\) eventually. The torus grid is periodic. A cell is good if it contains both colours already from the lower processes \(A_{N_j},B_{\tau N_j}\). The independent bad indicators have probability at most \(2\exp[-\min(1,\tau)N_j h^d]\le C N_j^{-c}\) for some \(c>0\) depending on the fixed parameters. There are \(O(R^{-d})=O(N_j/\log N_j)\) cells.

Use coordinate boxes on the cell grid. Start with one singleton box for each bad cell, and repeatedly merge any two boxes whose \(\ell^\infty\) grid distance is at most 2, taking their coordinate bounding box and keeping track of the total assigned bad cells. A box assigned \(k\) bad cells has each coordinate width at most \(2(k-1)\) in grid units: the two old widths add plus a gap at most 2. On the torus lift the two near boxes to the common local coordinate chart before taking the bounding box. Stop and call the operation a failure if a box first acquires \(K\) or more assigned bad cells. It then contains between \(K\) and \(2K-2\) bad cells in a box of width at most \(4K\); all intermediate torus lifts up to this point are unambiguous in the chart of diameter \(O_{K,d}(h)=o(1)\) (any shortest nearby lift gives such a containing box). A union bound over the \(O(R^{-d})\) grid locations and the finitely many sets of \(K\) cells in a \(4K\)-box gives failure probability \(O_{K,d,\varepsilon}(R^{-d}N_j^{-cK})\), summable for fixed sufficiently large \(K\).

On success, the terminal boxes are separated by grid distance at least 3 and every exterior cell is good. These exterior cells are face-connected. To see it, take an arbitrary grid path between exterior cells and replace each segment through a box by a path in its exterior one-cell \(\ell^\infty\) shell. The shell is face-connected: it is the union of the available face slabs of the once-enlarged box, and slabs in distinct coordinate directions meet along an edge slab. There is at least one available slab in each coordinate direction because no box reaches opposite boundaries of the cube; together with \(d\ge2\) this also joins the two opposite slabs of any fixed direction. On the torus use the local lift. No shell meets another box. Thus all exterior cells' vertices are in a single bipartite component at every \(n\) in the interval: within or across face-neighbor good cells their opposite colours are within \(r_n\) if \(\varepsilon\) is small. This main component is nonempty, since the separated bounded boxes cannot cover the connected grid.

Every other bipartite component lies inside a single terminal box. In fact if an allowed straight edge segment (shortest torus geodesic when applicable) leaves the union of boxes, it meets an exterior good cell. At any point of the segment one endpoint is within \(r_n/2\); a point of the opposite colour in that good cell is within \(r_n/2+\sqrt d h<r_n\) of that endpoint. So the edge belongs to the main component. A path between separated boxes must leave their union; a vertex outside is already in the main component. Thus, except on the summable grid failure events, any obstruction to \(A\)-connectivity has an \(A\)-containing bipartite component supported on a box of width \(O(K)\) grid cells, uniformly over the entire interval.

## 2. Two half-orthant void tests

Fix such a possible small component at some \(n\) in the interval. Work in a local Euclidean lift on the torus. In the cube classify its containing box by the \(j_0\) different coordinate boundary faces within distance \(3R+2h\) of that box; no opposite pair occurs for large \(j\). There are \(O_{K,d,\varepsilon}(R^{-(d-j_0)})\) possible locations for any grid anchor in boxes of this class: in the \(j_0\) near coordinates all anchors lie within \(O_{K,d,\varepsilon}(R)\) of the specified face. In the other coordinates the box lies over \(3R\) away from both faces. On the torus use \(j_0=0\) with no boundary faces.

Suppose first \(j_0<d\); choose as extremal coordinate one of the other directions. For the right-side test choose the grid cell of the rightmost \(A\)-vertex of the component in that coordinate, and let \(q\) be its center. In all the \(j_0\) near coordinates take the directions pointing inward, and in the extremal coordinate take the rightward direction. Denote by \(\mathcal K\) this closed coordinate cone of solid angle fraction \(2^{-(j_0+1)}\). Let \(S\) be the portion of the ball of radius \((1-C_d\varepsilon)R\) about \(q\) beyond the indicated faces of its cube, in every constrained coordinate. Choose \(C_d>2\sqrt d\), then \(\varepsilon\) small. Thus \(S\) is in the domain and any \(B\)-vertex there connects to the selected extremal \(A\)-vertex at distance \(<R\le r_n\). Let \(D\) be the union of the cells meeting \(S\) which contain at least one \(B\)-vertex of the component (whether or not that vertex lies in \(S\)). Necessarily the **lower** \(B\) process has no point in \(S\setminus D\). Also the lower \(A\) process has no point in
\[
                            D+(\mathcal K\cap B(0,R-\sqrt d h)).
\]
Indeed each point of this Minkowski sum connects at range \(R\) to a \(B\)-vertex in the selected summand cell, and is beyond the extremal \(A\)-cell in the extremal coordinate. Such an \(A\)-vertex of the component cannot exist. The sum lies in the domain: the near coordinates go inward, and the other coordinates have sufficient margin for displacements at most \(2R\). On the torus both sets fit into an injective local chart, as do the left-side sets below.

Write \(H=2^{-(j_0+1)}v_d R^d\). For fixed \(d\), \(|S|\ge(1-C'_d\varepsilon)H\) by trimming its sphere and \(j_0+1\) thin slabs, and \(D\subset q+(\mathcal K\cap B(0,R))\), since the trimming leaves a cell diameter of slack. Thus \(|D|\le H\). If \(D=\emptyset\), the rate cost of the empty \(B\) region, divided by \(N_j H\), is at least \(\tau(1-C'_d\varepsilon)\). Otherwise put \(s=(|D|/H)^{1/d}\in[0,1]\). Brunn–Minkowski gives a combined two-colour void cost divided by \(N_jH\) at least
\[
     \tau(1-s^d)+(1+s)^d-C_{d,\tau}\varepsilon .
\]
For \(s>0\) the derivative of the main part has the sign of \(((1+s)/s)^{d-1}-\tau\), which decreases with \(s\). Hence its minimum on \([0,1]\) occurs at an endpoint and is \(\min\{\tau+1,2^d\}\). Including the empty-\(D\) case, the rate cost is at least \(N_j H(M-C_{d,\tau}\varepsilon)\), where \(M=\min\{\tau,2^d\}\).

Apply the reflected test at the leftmost \(A\)-cell, with leftward direction in the same free coordinate and the same inward directions at the near faces. All test sets for the two sides are disjoint in the extremal coordinate, even when the two extreme cells coincide. On the torus their total span in each coordinate is \(o(1)\) in the common lift since the obstacle box has width \(O(Kh)\), so the projected test sets remain disjoint. For deterministic choices of the two anchor cells and \(D\)'s, the necessary joint void event therefore has probability at most
\[
                   \exp[-N_j\,2^{-j_0} v_d R^d(M-C_{d,\tau}\varepsilon)].     \tag{2}
\]
No randomness is conditioned on here: we enumerate all such choices. The two anchor cells are within \(O(K)\) grid units of each other and the \(D\)'s consist only of cells within \(O(\varepsilon^{-1})\) of their anchors, so apart from the first anchor location the number of possibilities is a fixed constant. When \(j_0=d\) in the cube, run just one test using one near coordinate as the extremal coordinate and its inward direction (choose the most inward \(A\)-vertex). All \(d\) inward directions give \(H=2^{-d}v_d R^d\), still a positive rate \(N_jH(M-C\varepsilon)\), and only \(O_{K,d,\varepsilon}(1)\) anchor choices are possible. Other coordinates remain inside the domain by the same inward argument.

For \(j_0<d\), the count \(O(R^{-(d-j_0)})\) and (2) give a summable quantity along \(N_j\) whenever
\[
       \frac{\alpha}{1+\eta}\, 2^{-j_0}(M-C_{d,\tau}\varepsilon)>1-j_0/d .
\]
The case \(j_0=d\) is automatically summable for positive \(\alpha\) after taking \(\varepsilon\) small. Thus, using §1, if \(\alpha>M^{-1}\) on the torus, or if \(\alpha>M^{-1}\max_{0\le j_0<d}2^{j_0}(1-j_0/d)\) in the cube, first choose \(\eta,\varepsilon\) small and then \(K\) large. Almost surely there is eventually no obstruction anywhere in the intervals; this proves the respective upper limits.

## 3. Robust isolated vertices and the exact boundary maximum

For the lower limit pick a codimension-\(j_0\) cube face with \(j_0<d\), and work in a fixed compact subset of its relative interior (on the torus use \(j_0=0\)). Choose \(\asymp r_{N_j}^{-(d-j_0)}\) disjoint balls of radius \((2+\gamma) r_{N_j}\) centered along this face, with \(\gamma>0\) fixed small. Their intersections with the domain have exactly \(2^{-j_0}\) times ordinary ball volume at all radii used below. In each trial require either:

* a point of \(A_{N_j}\) in the \(\gamma r_{N_j}\)-ball and no point of \(B_{\tau N_{j+1}}\) in the \((1+\gamma)r_{N_j}\)-ball; or
* exactly one point of \(A_{N_j}\) in the \(\gamma r_{N_j}\)-ball and no other point of \(A_{N_{j+1}}\) in the \((2+\gamma)r_{N_j}\)-ball.

For the first mechanism the success probability is \((1-o(1))\exp[-\tau N_{j+1}2^{-j_0}v_d(1+\gamma)^d r_{N_j}^d]\). For the second it is \(N_j2^{-j_0}v_d\gamma^d r_{N_j}^d\exp[-N_{j+1}2^{-j_0}v_d(2+\gamma)^d r_{N_j}^d]\), by independent Poisson increments. Each trial yields an \(A\)-vertex isolated in the projection throughout the entire interval, since \(r_n\le r_{N_j}\). The first has no \(B\)-neighbor, and in the second there is no other \(A\) at distance \(\le2r_n\). Disjoint trials are independent for each chosen mechanism. If \(\alpha<2^{j_0}(1-j_0/d)/\tau\) in the first case, or \(\alpha<2^{j_0}(1-j_0/d)/2^d\) in the second, select \(\eta,\gamma\) small so the success probability exponent is strictly below \(1-j_0/d\). The chance of no success anywhere is then at most \(\exp[-N_j^{c'}]\) for some \(c'>0\), after reducing \(c'\) to absorb powers of \(\log N_j\). This proves the matching almost-sure liminf.

Finally \(2^{j_0}(d-j_0)\) is maximized at \(j_0=d-2,d-1\), where both values are \(2^{d-1}\); comparing successive terms proves the claim. Taking countably many \(\alpha\)'s gives (1). The bi-colour full connectivity threshold can also be recovered by taking the larger of the two projected thresholds (when both types have at least two vertices, eventually almost surely), but (1) is the original projected question.

**Scope and priority.** The printed planar result is prior. The torus clause is exactly the author's stated all-\(d\) unchecked extension; the cube coefficient quantifies the boundary issue mentioned there. This is a fixed-\(\tau\) strong law under the source coupling, not a fluctuation law nor a claim when the ratio of intensities varies with \(n\).