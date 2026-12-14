# Cubical spheres with quadratically many facets

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r432.md). This is not peer review or formal verification.

Proposed proof, pending external review.

**Theorem.** Fix $d\ge3$. Among cubical $d$-spheres with at most $n$ vertices the maximum number of $d$-cubes is
$$
 \Theta_d(n^2).
$$
We use topological cubes with the common-face intersection property. There is no assertion of shellability or convex polytopality.

[Avvakumov–Hubard, Theorem 1.1 and p. 2](https://arxiv.org/pdf/2503.18047#page=2) obtained $\Omega_d(n^{5/4})$, already disproving the proposed neighborly growth order for spheres. They raised the possibility of a subquadratic upper bound. The result here excludes such a bound for unrestricted cubical spheres. The upper bound itself is the familiar diagonal count: no two distinct cubes of the same dimension can share an opposite vertex pair, by the common-face property.

**Idea.** In dimension three start with a cubical mapping torus having $O(p)$ vertices and $\Theta(p^2)$ cubes. It is not a sphere. A second fibration of the same manifold has a base surface of genus $3(p-1)$, on which a triangular system of curves has bounded individual lengths in a suitable decomposition. Twists along those curves and one additional filling change the manifold to the $3$-sphere. Only $O(p)$ cubes need to be replaced, by complexes with $O(p)$ vertices in all. In particular we do not triangulate or refine the entire high-density manifold.

## 1. Two surfaces and the initial manifold

Let $p\ge7$ be coprime to $6$. Write
$$
 G=(\mathbb Z/p)^2,\qquad a_i=(1,i),\quad 0\le i\le3 .
$$
Each $a_i$ spans a cyclic subgroup $A_i$ of order $p$, and any two different $a_i$ are a basis since the determinant is a unit.

On the boundary of a $3$-cube pair the eight vertices into four antipodal pairs labeled $0,1,2,3$. Join each pair by a piecewise linear slit, the slits mutually disjoint, and enclose them in disjoint closed disks $D_i$ containing no other marked points. This is possible by drawing arcs successively: the complement of disjoint arcs in the sphere is connected, as one sees by enclosing them in disjoint disks, and one may avoid all other marked points. Take the slits transverse to edges away from their endpoints. This base pattern is fixed throughout.

Take copies of the slit sphere indexed by $g\in G$. Glue the first bank of slit $i$ on copy $g$ to the opposite bank on copy $g+a_i$, by the underlying projection. Include the endpoints in this gluing. The result is a connected closed orientable surface $M$. Indeed one has a covering off the slit endpoints; at an endpoint of slit $i$ the $p$ sectors indexed by one coset of $A_i$ glue cyclically into a disk. Connectivity follows since $a_0,a_1$ generate $G$. The sheet translations act freely off the branch points and with stabilizer $A_i$ above either endpoint of slit $i$.

Lift the original quadrangulation by taking the components over each open cell as cells. Each lifted square closes homeomorphically onto the base square: it lifts sheetwise away from its corners, and a lifted corner sector closes at a single branch vertex. Two different base corners on the same square have different pair labels. Hence two lifts of the same square sharing two vertices are equal: the translation between them lies in the intersection of two distinct $A_i$, which is trivial. The same applies to two lifts of a base edge sharing both endpoints. Distinct base squares can share only an edge or a subset of it, and lifted squares over them which share both endpoints of that edge must therefore share the edge. This verifies the common-face property. The resulting cubical surface $Q$ has
$$
 f_0(Q)=8p,\qquad f_1(Q)=12p^2,\qquad f_2(Q)=6p^2.           \tag{1}
$$
Its graph is bipartite by projection.

Let $h$ be translation by $(0,1)$. Its order-$p$ group acts freely on $M$, including at the branch vertices since $A_i$ projects isomorphically to the first coordinate. Write $\Sigma=M/\langle h\rangle$. Thus $\Sigma$ is the surface obtained by the same slit construction on sheets $j\in\mathbb Z/p$, with *every* slit shifting $j$ to $j+1$. The map $M\to\Sigma$ is unbranched, and
$$
 \chi(\Sigma)=\chi(M)/p=8-6p,\qquad g(\Sigma)=3(p-1).
$$

Use the mapping torus
$$
 N=(M\times\mathbb R)/((x,t+1)\sim(hx,t)).
$$
With any fixed even number $L\ge4$ of equal intervals per time unit we get a cubical $3$-manifold: the prisms over $Q$ are glued at the seam by a cubical automorphism. The intersection property holds since distinct time intervals in the time circle meet in at most one endpoint and the spatial intersections are cubical. The graph is bipartite since $h$ preserves the base coloring and $L$ is even. The counts are
$$
 V(N)=8Lp,\qquad f_3(N)=6Lp^2.                              \tag{2}
$$

There is also a projection $N\to\Sigma$ induced by $M\to\Sigma$, with fiber the circle $\mathbb R/p\mathbb Z$ acting by time translation. This is a trivial oriented circle bundle: its transition functions are constant translations from a finite cyclic group. For example the monodromy homomorphism $\pi_1(\Sigma)\to\mathbb Z/p$ lifts to an integral homomorphism since the abelianization is free abelian. A circle map representing this integral class, lifted to the universal cover and with sign chosen to absorb the translation, gives an equivariant real height and hence a section. Equivalently, pulling the bundle back along $M\to\Sigma$ trivializes it, so its Euler class is killed by $p$ and is zero in $H^2(\Sigma;\mathbb Z)\cong\mathbb Z$.

The next section arranges a trivialization with controlled geometry where it is needed.

## 2. A short system of curves on the quotient

Use the labels $0,1,\ldots,p-1$ in that order for the sheets of $\Sigma$. The complement of the four open disks lifts to $p$ copies $S_j$ of a sphere with four holes. Over each slit disk $D_i$ lies one **hub** $B_i$, a sphere with $p$ holes. It attaches at its $j$-th hole to the $i$-th circle of $S_j$.

Here is a useful model for a hub. The slit disk on one sheet is an annulus; one boundary circle is the attachment circle, the other consists of two banks joining the branch endpoints. Cut off a small corner at each endpoint of the banks on every annulus. The remainder is a rectangle with a single hole, the shortened banks being its left and right sides. In the hub these rectangles form a cyclic band, with its holes in the order $0,\ldots,p-1$, and the corner sectors at each end form two disk caps called north and south. The gap from the last hole to the first will not be used for connecting curves. Rectangles, sheets, and their markings can be chosen from fixed piecewise linear models.

For $1\le i\le3,\ 1\le j\le p-1$ use the following simple closed curves:
* $\alpha_{i,j}$ is the attachment circle of $S_j$ to $B_i$.
* $\beta_{i,j}$ goes from $S_{j-1}$ to $S_j$ across the gap between consecutive holes in $B_i$, and back via the corresponding gap in $B_0$. Inside each of the two sheets join the $i$-circle and the $0$-circle by an arc.

Choose the arcs in each gap close to its equator, from facing sides of neighboring holes. Use parallel copies for the three arcs in a gap of $B_0$. In $S_0$ use disjoint arcs from the $0$-circle to the three other circles, choosing the order of the parallel copies accordingly. Elsewhere crossings between different $\beta$'s are allowed. All curves can be piecewise linear, away from the caps, with transverse incidences and using fixed local patterns. Each individual curve traverses only a bounded number of the fixed pieces. The $\alpha$'s are disjoint. The curve $\beta_{i,j}$ crosses $\alpha_{i,j}$ once and, when $j>1$, crosses $\alpha_{i,j-1}$ once; it misses every other $\alpha$.

Cutting along all $\alpha$'s leaves a connected planar surface. Indeed the incidence graph of the pieces retains the spokes from every $S_j$ to $B_0$ and from $S_0$ to each other hub, a tree of planar pieces. In particular the $\alpha$'s form a cut system.

Two further choices will be useful.

* There is a closed disk $D$ disjoint from all the curves and containing all eight branch points of $\Sigma$ in its interior, together with the small cap disks. In each hub the unused gap between the last and first holes connects its north and south caps and accesses an unused part of its attachment to $S_0$. Within $S_0$ the three disjoint connecting arcs cut the four-holed sheet into a disk, so a tree avoiding those arcs can join the four access points. Take a small regular neighborhood of the resulting tree of caps and connecting arcs. It may be chosen to include a regular point $b$ in $S_0$ in the interior of a lifted base square, with a small disk about $b$.
* From the vicinity of $b$ there is an access path to each $\alpha_{i,j}$ avoiding all curves until its endpoint, approaching from the hub side. Use the tree to the north cap of $B_i$, then approach the exposed upper part of the $j$-th circle from above the equatorial arcs. These paths need not have bounded length; they will be used only for a fundamental group argument.

We now give the controlled section on the part containing the curves. On each cut sheet $j$ use the lift $(j,0)$ to write a section as a time coordinate modulo $p$. Across slit $i$ the bank in sheet $j$ is identified upstairs with the bank in $(j+1,i)$; that lift at time $t$ represents the lift $(j+1,0)$ at time $t+i$. Thus we may give the first bank height $0$ and the second bank height $i$. Give $S_j$ and all its attachment circles height zero. On each truncated rectangle with a hole extend these values piecewise linearly in $[0,3]$, using fixed templates (interpolate across top and bottom). This defines a section outside the open cap disks, including a neighborhood of every curve. Restrict it to the complement of $\operatorname{int} D$. It extends across $D$: relative to any global trivialization its boundary value has winding zero since $\partial D$ bounds the complementary surface. We can use a piecewise linear extension, constant in local lift coordinates near $b$. There is **no** complexity requirement inside $D$. In particular this single global section has bounded-complexity local descriptions on all the curves, even though no such assertion was made at the branch points.

## 3. Changing the manifold to a sphere

Use this section to identify $N=\Sigma\times(\mathbb R/p\mathbb Z)$, and let $F$ be $\Sigma$ minus a small open disk about $b$ inside $D$. Consider $F\times(\mathbb R/p\mathbb Z)$, i.e. remove one regular fiber with a tubular neighborhood. At distinct page times make the following modifications: cut the product open at that page and identify the lower side to the upper side by a single Dehn twist on the indicated curve. First do all the $\alpha$'s, then the $\beta$'s in order of **increasing** $j$, ties in any fixed order. All the $\alpha$'s are disjoint and can equally well be twisted on one page. Use times so the chronological composite on the fiber $F$ is
$$
 \phi = T_{\beta_g}\cdots T_{\beta_1}\,A,\qquad
 A=\prod_{s=1}^g T_{\alpha_s},
 \qquad g=3(p-1),                                                \tag{3}
$$
where the pairs are indexed in the indicated order. Either direction of each individual twist works.

This is a local operation. In an annulus about a curve, times a small interval, the change is cutting the solid torus across the middle annulus and gluing by the twist. Since the twist fixes both rims, the new piece is again a solid torus with a changed boundary marking. Indeed undo the twist on one half to identify the two halves with an ordinary product. Outside this solid torus nothing changes. We may equally use a sufficiently thin product tube about the same page curve, with the same page framing.

Finally fill the boundary torus $\partial F\times(\mathbb R/p\mathbb Z)$ by $\partial F\times D^2$, so the **time circle** bounds a disk. This is a different filling from the original neighborhood of the regular fiber. The closed manifold now has the open book with page $F$ and monodromy (3), up to replacing the return convention by its inverse.

### Fundamental group check

Take a basepoint on $\partial F$ and use twists fixing that boundary. By van Kampen, the mapping-torus group has one additional time generator implementing $\phi_*$ by conjugation. Filling kills this generator, so the resulting group is
$$
 \Gamma=\pi_1(F)\big/\langle\!\langle \phi_*(x)x^{-1}:
                  x\in\pi_1(F)\rangle\!\rangle.                \tag{4}
$$
All statements about killing an unbased curve below mean killing its conjugacy class. We use the elementary effect of a twist: at a transverse crossing the image of a path inserts one turn around the core, with sign depending on orientation and twist. This follows by cutting the annulus into a strip. In particular if a core is trivial in $\Gamma$, its twist can be deleted when it is the **last** map applied to any based loop before taking its image in $\Gamma$.

First we kill the $\beta$'s in descending order. Represent $\alpha_s$ as a based loop by the access path of §2, the circle, and the reverse path. The small disk removed about $b$ can be avoided by starting with arcs along its boundary. The access paths may be chosen to land away from all $\beta$ crossings. The $\alpha$ twists can be supported on the sheet side of each attachment circle, fixing the circle itself and these access paths, which approach from the hub side. Thus $A$ fixes the based loop. For $t<s$, $\beta_t$ misses $\alpha_s$ by the incidence pattern, and misses the access path as well; use thin annuli. Assuming the $\beta_t$ with $t>s$ have been killed, their twists may be deleted last-to-first in (4). Only the $\beta_s$ twist remains on this loop. It inserts a single conjugate of $\beta_s^{\pm1}$ because there is exactly one crossing. Equality of the **based** elements in (4) kills $\beta_s$. This proves the induction; equality merely of free homotopy classes would not suffice.

All $\beta$ twists can now be removed in (4), leaving the relations with $A$. Use a loop representing $\beta_s$, this time in ascending order of $s$. The original loop is trivial in $\Gamma$, hence so is its image under $A$. A base path only conjugates the image of the free loop. On the free loop the twists insert one turn about $\alpha_s$ and possibly one turn about an earlier $\alpha$ already killed. Since the $\alpha$ annuli are disjoint, this kills $\alpha_s$.

Finally the two systems normally generate the entire group of $F$. After killing the $\alpha$'s the cut-open planar surface contributes no generators: its boundary loops are the two copies of each killed curve and the original boundary, the latter also trivial by their planar product relation. Rejoining the pairs leaves one generator for each crossing of a paired cut, for instance by van Kampen using arcs in the planar part to a common point. In this quotient the word of $\beta_s$ crosses cut $s$ once and at most one earlier cut once. Successively killing these words in ascending order kills every generator. Thus $\Gamma=1$, not merely $\Gamma^{\rm ab}=0$. The closed connected $3$-manifold is a $3$-sphere by the Poincaré theorem.

## 4. Cost of the modifications in the original cells

We specify the positions of the product tubes in the **original** cubulation (2). The page parameter is measured modulo $p$, but the old time cells have length $1/L$ in the local lift coordinates of §2. Use one fixed offset in $(0,1)$ for all the $\alpha$ twists, and offsets
$$
 j+\varepsilon_i\qquad(1\le i\le3,\quad 1\le j\le p-1)
$$
for the $\beta_{i,j}$ twists, with distinct fixed $\varepsilon_i\in(0,1)$ in the desired tie order. Thus even twists with the same projection to the surface at a crossing are separated in page time. The regular fiber through $b$ is disjoint from all of them.

Each page curve is a translate of the graph of the section over a path of bounded complexity in the fixed local pieces. Move the curves in general position relative to the lifted base quadrangulation on $\Sigma$, preserving the incidence and access properties: they miss all base vertices and cross base edges transversely. Choose the time offsets generically to avoid the old horizontal grid at these crossings and at piecewise linear breakpoints, and to avoid segments lying in horizontal grid planes. Only finitely many patterns are needed, since changing $j$ by an integer does not change the grid offsets. Thus the page curves miss the old $1$-skeleton and cross old $2$-faces transversely a bounded number of times per curve. In chart coordinates this follows just by cutting each of their boundedly many segments at spatial face boundaries and at the $1/L$ time grid, since each segment's height variation is bounded. The bank identifications change the time coordinate by an integer in these charts and do not affect the count.

There is also a uniform bound on the number of curves meeting any single old cube. Its image in $\Sigma$ is a single lifted base square. Such a square meets only boundedly many of the sheet and sector patterns used by the curves: cut a base square by the fixed slits and disk markings, and its lift contains a single copy of each resulting open piece. At a branch corner it occupies only one lifted corner sector, and all the curves avoid the branch caps. Each local pattern is visited by only boundedly many curves, since connectors use only consecutive holes. The extra vertical fiber meets $Lp$ cubes in succession, with a single passage per cube: $b$ is interior to a base square, and its $p$ lifts lie in distinct squares of $Q$. Its product tube can be chosen inside these prisms over a small disk about $b$.

Consequently we can take the disjoint tubes thin enough that they affect only $O(p)$ cubes, with boundedly many passages in each, through disjoint disk apertures in the interiors of old square faces. Their core segments are proper arcs in each such cube. Indeed none of the closed curves can lie inside a single cube: the projections of $\alpha,\beta$ have nonzero algebraic intersection with a partner on $\Sigma$, and the vertical fiber traverses the entire time grid. In a chart on an old cube the thin tubes may be made piecewise linear, with a bounded number of pieces, using transverse product disks along each segment and at bends. For the page curves the annulus direction in the graph of the section and the vertical direction give the prescribed framing with bounded complexity per curve. This construction can be made on the fixed local templates, translated in the sheets, with sufficiently small widths. In particular no time interpolation through a fan at a branch point is used.

We now have the following pieces to remesh:
1. Each affected old cube with the open tubes removed is a compact $3$-manifold with connected boundary: remove neighborhoods of disjoint properly embedded arcs, replacing pairs of disks in the boundary sphere by annuli. This need not be assumed to be a handlebody. Its piecewise linear complexity is bounded, uniformly in $p$.
2. Each replacement solid torus at a page curve has bounded complexity, including the boundary marking by a single twist in a bounded-complexity framing. One may take a fixed piecewise linear annular twist (a shear by one turn in annulus coordinates) in the product model.
3. The replacement for the regular fiber has a boundary grid running once around a short aperture and along $Lp$ successive segments. The time circle becomes the meridian. In the constant local section near $b$ the marking is just a product marking. It has complexity $O(p)$.

The remeshing below will keep every unaffected cube unchanged.

## 5. Relative cubulations

### A relative filling lemma

Suppose a compact piecewise linear $3$-manifold $W$ has connected boundary with a prescribed cubical quadrangulation $R$. Suppose its graph is bipartite and its total number of squares is even. If $W$ has a triangulation with $t$ tetrahedra inducing a refinement $T$ of $R$ on the boundary, then it admits a cubulation with $O(t)$ cubes **inducing exactly $R$**, and we can require every cube to meet that boundary in at most one face.

Use the ordinary cubical subdivision of the triangulation. Its cubes correspond to intervals $[\sigma,\tau]$ of nonempty faces of the simplicial complex, realized by the chains in those intervals within the barycentric subdivision: a Boolean interval gives the chain triangulation of a cube. Intersections are common faces by intersecting intervals. Each tetrahedron gives four $3$-cubes. On the boundary this gives a refinement $R'$ of $R$ with three squares per triangle of $T$, hence an even total since the number of triangles in a closed triangulated surface is even. Each old edge splits into an even number of edges.

We detail the collar between $R$ and $R'$, following [Avvakumov–Hubard, §2.3](https://arxiv.org/pdf/2503.18047#page=6), with parity changes made on **side** disks so neither end is changed. Use $R$ on the bottom of $\partial W\times[0,1]$, $R'$ on top. Split each vertical edge over one bipartition class of $R$ in two, leaving the others whole. The side polygon over an old edge now has even length at least six: one bottom edge, evenly many top edges and three vertical edges. Join a center to alternate vertices to quadrangulate this polygon. Inset each sector (replace a square by a central square and four surrounding squares) so each small square meets the polygon boundary in at most one edge or vertex. Use each side disk consistently on both sides.

For each old square $E$ the prescribed boundary of $E\times[0,1]$ is a cubical $2$-sphere. The number of these spheres having an odd number of squares is even: the two ends have even totals, and each side occurs twice. In the connected dual graph of $R$ pair those odd faces by paths and take the symmetric difference of the path edge sets. On each selected shared side toggle parity by replacing one small square with **eight** squares on a disk with unchanged boundary. For such a disk, radially quadrangulate the boundary of a triangular prism (join each facet center to its vertices and erase the original edges), then remove the interior of one quadrangle. The nine old edges give nine squares meeting face to face by the incidences of the prism. In particular the other squares meet the removed one in faces, so this replacement preserves the required intersections. This disk is bipartite, as is any quadrangulated disk, and extends either alternating coloring of its rim. Now each prism boundary has even square count, and the sum of all counts is $O(t)$.

Use [Eppstein, Theorem 2](https://arxiv.org/pdf/cs/9809109#page=9), as in [Avvakumov–Hubard, Lemma 2.6](https://arxiv.org/pdf/2503.18047#page=5): an even cubical quadrangulation of the $2$-sphere bounds a cubulated $3$-ball of linear size. Fill each prism boundary, using a further product layer on its boundary, preserving the outside pattern, so every cube of a filling meets the prescribed boundary in at most a single face. Likewise put a product layer on the boundary of the central subdivided manifold before gluing. Prescribed faces on the interfaces already meet face to face, and these layers ensure the same for the glued complex. The result is $W$ with a collar, since replacing a ball relative to its boundary does not change the space. A last product layer on the outside of the assembled collar ensures the stated boundary property. This proves the lemma, including the linear bound.

### Boundary patterns on the pieces of §4

Fix the original bipartition of $N$. On the untouched squares use the original four edges, vertex colors and one square. For **each pierced old square** choose once, on its two sides simultaneously, the following boundary pattern:
* leave the four old edges intact;
* use four edges around each aperture;
* quadrangulate the square minus the aperture interiors with an **odd** number of squares, with a bipartition extending the original coloring.

Indeed, inset the original square once, saving the outer ring. Subdivide the interior by enough further insets to have at least as many squares as holes. In each of that many distinct squares inset twice more, then remove the interior of the innermost square, leaving disjoint interior holes with a full ring at each hole. Carry this pattern by a piecewise linear homeomorphism onto the actual punctured square, prescribing the old outer boundary and cyclically compatible hole markings. Insetting extends a bipartition, and removing interiors preserves it. If the count is even, use the eight-square replacement on one retained square. Lastly inset every retained square once more, adding four per square. Now every small square meets the union of the outer rim and hole rims in at most one edge or vertex: before this last inset every non-rim edge has at most one endpoint on the rims by the reserved rings (the parity disk adds no chord of its own rim). Each surrounding square of the last inset contains just one old edge and its endpoints from the boundary of the square being inset.

For every passage through a cube, the tube annulus between its two apertures gets a product of a four-cycle and a path. Use two or three intervals in the path. In product parameters compatible with the tube framing match the four corners at the two ends, choosing the markings consistently along the tube. The two alternating colorings of the end cycles either agree under that match or are opposite. In the first case take two intervals, in the second take three. Thus the prescribed coloring extends across every annulus, and its square count is always even. Each annular square reaches at most one end. This works also if the two apertures lie in the same old face. A boundary torus made up of these annuli consequently has an even number of squares, with a consistent global coloring. For the vertical fiber in particular use identical angular markings in the constant product coordinates near $b$. Its torus is the product of a four-cycle and a cycle of length between $2Lp$ and $3Lp$ (even by the coloring), without any shift on return.

On each affected cube with the open tubes removed, the prescribed boundary is connected. There are six old-face patches, punctured or not, each contributing an odd number of squares. There are also the annuli, each contributing an even number. Thus here too we have even total and a bipartite graph. This verifies the two hypotheses separately **for each filling**, not merely modulo two on the whole surgery link.

All the boundary patterns are cubical complexes. Indeed distinct old faces overlap only on old edges or vertices, the aperture closures are disjoint in the interiors of faces, and annular strips meet the rest only on the specified aperture cycles. The prescribed subdivisions ensure common-face intersections there; two or more layers in every strip prevent one square from meeting two apertures. Along any entire closed tube the annuli form a cubical torus: the total number of layers is at least four since each curve has at least two passages, and the end matches are cyclic isomorphisms. The use of a common pattern on both sides of each damaged old face is essential.

### Relative triangulations and gluing

In the first two types of pieces in §4 the preceding prescriptions have bounded piecewise linear complexity, and a triangulation inducing a refinement requires only bounded size. For clarity, in the old cubes all arrangements consist of boundedly many piecewise linear segments and tube patches in fixed local models. One can subdivide by the planes of these patches, adding planes through patch edges to respect their subdivisions, and triangulate the resulting bounded collection of convex cells by barycentric subdivision. The punctured-square patterns may be drawn with bounded complexity: there are boundedly many disjoint polygonal holes of bounded complexity, and after triangulating by such arrangements there are only finitely many combinatorial types with these rim markings. On each type fix the required punctured-square pattern piecewise linearly, transferring it by the simplex identifications. For the bounded solid tori use the product annulus model for the twist, split into two halves, with bounded piecewise linear reparametrization by the single twist on one half. The boundary markings in the tube framing have bounded complexity, since each page curve has boundedly many segments, the page framing is piecewise linear in the fixed templates, and the successive aperture corners can be matched in those parameters. Thus the same bounded subdivision argument applies in the product charts. The triangulations need not agree across pieces: only the final **quadrangulations** must agree. For the long replacement solid torus the product grid above extends by taking a four-edge circle times a disk fan on the long boundary cycle and subdividing into tetrahedra, using $O(p)$ tetrahedra. Here the disk is in the time direction, not in the aperture direction.

Apply the relative filling lemma to all the pieces and glue according to §3. Every replacement cube meets its prescribed outer boundary in at most a single face. Consequently the interface checks just made imply common-face intersections also between cubes of different pieces, including intersections at aperture cycles and old edges. Untouched original cubes cause no extra intersections: an old face they share with an affected cube has no aperture and remains intact, and all original edges remain intact. Thus we have a genuine cubical complex on the manifold identified in §3, at a cost of $O(p)$ new cubes and vertices in total.

## 6. Counts and higher dimensions

At most $O(p)$ of the $6Lp^2$ original cubes have been removed. The resulting $3$-sphere has $O(p)$ vertices and $\Omega(p^2)$ facets.

For dimension raising use [Avvakumov–Hubard, §2.1](https://arxiv.org/pdf/2503.18047#page=3). Remove the relative interior of one facet of the constructed sphere to obtain a ball $B$. Take two copies of $B\times I$ and join their boundaries by the intervening cylinder $\partial(B\times I)\times I$, where $I$ is a single edge. The result is the next sphere, with the cylinder ensuring common-face intersections. One can work piecewise linearly throughout: in dimension three the triangulated $3$-sphere is standard PL, and the punctured spheres and product constructions thereafter are PL balls and spheres. This step multiplies the vertex count by at most four and gives at least twice the previous facet count minus two. Thus for fixed $d$ the sphere has at most $C_dp$ vertices and at least $c_dp^2$ facets for large $p$. Choosing $p\equiv1\bmod6$ just below $n/C_d$ proves the theorem.

This argument supersedes the [earlier $3/2$ construction](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/cubical-sphere-many-facets/PROOF.md); the latter is not needed here.

In the induction, write the raised sphere as $\partial(B\times I^2)$. Mark the boundary of the punctured PL ball $B$ by the boundary of the removed standard cube; the marking extends across $B$ by the PL Alexander trick. In the raised sphere, select the next removed facet from $e\times I^2$ for a marked boundary facet $e$. In product coordinates the complement of that facet is a PL ball, so the inductive puncturing step needs no general Schoenflies assertion.
