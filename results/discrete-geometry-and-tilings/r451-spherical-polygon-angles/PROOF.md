# Which angles occur on spherical quadrilaterals?

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r451.md). This is not peer review or formal verification.

We give a finite criterion for the angle question in [Eremenko, *Possible shapes of spherical quadrilaterals*](https://www.math.purdue.edu/~eremenko/dvi/quadr.pdf). Eremenko's [problem index](https://www.math.purdue.edu/~eremenko/uns1.html) lists the note under 2014; the linked PDF is the July 2025 update. It applies to labeled corners in prescribed cyclic order. It does **not** prescribe a conformal modulus or count solutions with a specified modulus.

## 1. Result

A spherical polygon is a metric disk of curvature one with geodesic sides and boundary corners of angles $\pi\alpha_i>0$ in cyclic order; the interior is nonsingular. As usual a removable corner ($\alpha_i=1$) can be marked. There is no simplicity condition on the image of the developing map, and angles can be arbitrarily large. Use half-turns for angles and decompose
$$
 \alpha_i=2h_i+e_i+x_i,\qquad
 h_i\in\mathbb Z_{\ge0},\quad e_i\in\{0,1\},\quad 0\le x_i<1.
 \tag{1}
$$

**Theorem.** For each fixed $e$ the realizable ordered angle vectors for spherical quadrilaterals are an effectively specified **finite union of products**
$$
 \{(h,x): h\in H,\ x\in X\},                                     \tag{2}
$$
where $H$ is semilinear (a finite union of translates of finitely generated additive submonoids of $\mathbb Z_{\ge0}^4$, by vectors in the same orthant), and $X$ is given by rational linear equalities and strict inequalities. This is a single finite description for unbounded $h$, not just finiteness on bounded boxes. In particular, the set of angles is definable in the additive real structure with an integer predicate.

For every fixed number $n\ge3$ of sides the same conclusion holds with $X$ given by semialgebraic conditions over $\mathbb Q$ on $(\cos(\pi x_i))_i$. In either assertion keep only positive angles; equivalently split off the cases $x_i=0$ when imposing positivity.

The proof gives the criterion by finite constructions, not a short list of inequalities. For **a single input** the direct test in §§2–4 and 7 avoids the much larger automata of §§5–6. It needs only a bounded search through gluings and, for quadrilaterals, rational linear comparisons. No genericity or strictness assumption on the angles is required.

**Background and scope.** The starting point is the net of the developing map, not a new representation: see [Eremenko–Gabrielov–Tarasov, *Spherical polygons and differential equations*, pp. 8–9](https://www.math.purdue.edu/~eremenko/dvi/quadr-noslides.pdf#page=8). See [Gabrielov, *Classification of generic spherical quadrilaterals*, Introduction and §5](https://www.math.purdue.edu/~gabriea/quad-generic.pdf) for the much more detailed classification with four distinct supporting circles and no triple intersection, the pyramids governing fractional angles there, degenerations, and references for previous classifications including integer angles and spherical rectangles. The question here includes coincidences and all multiple intersections, in particular the nongeneric noninteger cases. Our contribution is a uniform finite decision and structure theorem: control multiplicities by antipodal cancellation and handle arbitrarily large angles using bounded width of the pulled-back triangulations. We do not claim the individual previously classified cases, or a classification at fixed conformal type.

## 2. Finite target data

Orient the polygon and take the developing map into the oriented unit sphere. It is an orientation-preserving local isometry in the interior and maps a corner neighborhood as a spherical sector, with the polar angle allowed to run through more than one turn. These descriptions follow by developing the simply connected interior and using the ordinary local half-disk and conic sector models at the boundary. Orient each side in positive boundary order (interior on the left). Let $u_i$ be the unit normal of its oriented supporting great circle $C_i$, so that the direction at $v\in C_i$ is $u_i\times v$. Write $v_i$ for the target point of corner $i$, between sides $i-1,i$. All indices are cyclic.

The two bounding rays at $v_i$, in order around the **positive** interior sector, are
$$
 u_i\times v_i,\qquad -u_{i-1}\times v_i.
$$
Their dot product is $-u_{i-1}\cdot u_i$. Consequently the required distance between adjacent normals, in half-turns, is
$$
 d_i=\frac1\pi\arccos(u_{i-1}\cdot u_i)=
 \begin{cases}1-x_i & e_i=0,\\ x_i & e_i=1.\end{cases}             \tag{3}
$$
In addition, if $x_i>0$ the positively directed angle between those rays modulo one full turn must be less than $\pi$ when $e_i=0$, greater than $\pi$ when $e_i=1$. If $x_i=0$ they are the same ray for $e_i=0$ and opposite rays for $e_i=1$. These tests are part of the target data; they determine the angle modulo a full turn, including its sign. All these statements concern the tangent plane with outward sphere orientation.

Take the arrangement of the **distinct unoriented** circles, retaining all oriented labels. Use as vertices all pairwise intersections and all $v_i,-v_i$, recording identifications. Even with just one supporting circle this gives at least two antipodal vertices. The edges are the consecutive arcs. The faces are spherical convex polygons, lunes or hemispheres: they are the open sign chambers of the central planes. Each has embedded closed disk closure, and the edges have embedded closures. Retain the oriented cyclic orders, the labels of oriented sides on the edge paths and all corner labels. Take the barycentric subdivision to get a simplicial triangulated sphere $T$. Edge and face centers can be chosen inside the respective cells, with geodesic subdivision arcs (one may use midpoints and radial arcs from an interior point of a face). We need only the oriented combinatorics of this subdivision and its marked circle paths.

There are only finitely many such data for fixed $n$, effectively enumerable. More explicitly one can list parallel classes and signs, oriented intersections
$$
 \pm (u_i\times u_j)/|u_i\times u_j|
$$
for nonparallel pairs, all coincidences among these and $v_i,-v_i$, membership in circles, vertex orders on each oriented circle, and orders of incident rays at each vertex. These determine the cells by following consecutive edges around faces. The requirement that the data be realized, including $v_i\in C_{i-1}\cap C_i$ and (3) and the sector tests, is semialgebraic in the vectors and $\cos(\pi x_i)$: use the dot products in (3), and cyclic orders can be tested by signs of oriented determinants and dot products, splitting a circle at a reference ray and its negative. In (3), $u_{i-1}\cdot u_i=(-1)^{e_i+1}\cos(\pi x_i)$. Real quantifier elimination therefore gives the claimed general $X$. For four circles §7 gives an elementary rational linear version. In every case a fixed realizable datum has exactly the same combinatorial tests below for **every** realization in $X$.

## 3. The gluing test for fixed target data

Use copies of the oriented triangles of $T$, gluing along edges with matching target labels by the identity in the target. A precise test for the resulting labeled complex $K$ is as follows.

1. It is a finite simplicial triangulation of a closed topological disk, with each triangle sent to a triangle of $T$ by its labels. Across an interior edge the two incident faces map to the **two different** incident target faces. This gives a consistent orientation from $T$.
2. Every interior vertex link goes once around its target link, so is an isomorphism of cycles. The boundary is marked at distinct vertices $a_i$ with labels $v_i$ in positive order. Each side from $a_i$ to $a_{i+1}$ follows the selected oriented circle path $C_i$, possibly winding. At every unmarked boundary vertex the fan maps to one half-turn, from the forward ray to the reverse ray on that path.
3. Let $D_i$ be the number of sectors in the cyclic link of $v_i$ in $T$. Let $b_i$ be the number of consecutive sectors from the first bounding ray in §2 to the second in positive order, in $[0,D_i-1]$, thus zero for matching rays. The number of incident triangles at $a_i$ must be
$$
 n_i=b_i+D_i h_i.                                                  \tag{4}
$$
All fan tests here are combinatorial. Indeed on the path link of a boundary vertex the sectors follow one another in positive order, starting at the outgoing boundary ray, by the nonfolding condition and the orientation. At an unmarked boundary vertex the target half-turn is the fixed sequence of sectors between the two rays of its circle. At a corner, (4) counts the additional full turns.

Any gluing passing the test gives the metric by using the corresponding spherical triangles of **any** allowed target realization. The interior edge and link tests give smooth interior charts; the boundary tests give geodesic sides with the required sectors. In particular no assumption on injectivity of an entire developed side was imposed.

Conversely the preimage of the arrangement before subdivision gives such a gluing after subdivision. For detail, an open face has no boundary preimages. Its preimage maps properly to it by compactness of the disk and is a local homeomorphism, hence is a finite covering if nonempty. It is a disjoint union of single sheets since the face is simply connected. Each inverse extends to the closed face: the interior of a chamber is geodesically convex for the shorter arcs between its points, and the inverse preserves lengths of these arcs. It is therefore 1-Lipschitz into the completed metric disk. The extension is injective by composition with the developing map. Over the open edges the same covering argument holds for the restricted preimage, including boundary arcs, since corners map to vertices. The preimages of vertices are finite by compactness and the local sector models. These models give the incidences, including when several lifts have the same label. Thus there is a finite regular cell decomposition, possibly with parallel edges before subdivision. Subdividing source and target simultaneously by cell flags gives simplicial complexes: each simplex is uniquely specified by its chain of incident cells. This proves the exactness of the test.

## 4. A direct bound for individual inputs

For a point $y$ off the supporting circles let $m(y)$ be the number of preimages under development. The crucial bound is
$$
 m(y)\le m(y)+m(-y)\le
 \tfrac12\big(\textstyle\sum_i\alpha_i-n+2\big)+n.                 \tag{5}
$$
In fact $m(y)+m(-y)$ oscillates by at most $n$. Join generic points by a shorter great circle arc and also use the antipodal arc. The endpoints can be perturbed within their faces so both arcs avoid arrangement vertices and cross transversely. Each arc crosses a given supporting circle at most once. At such a crossing the jump of $m$ is the signed number of boundary passages through that point: interior sheets give no jump, and a boundary passage supplies a sheet on its left. Count each side individually, including when several sides use that circle. At the antipodal crossing the sign for that side reverses because the left side has equation $u_i\cdot y>0$. The numbers of passages through a point and its antipode differ by at most one on a side, since it traverses full turns followed by less than a turn. Hence each side contributes at most one in absolute value to the combined change. The spherical average of the sum of the two multiplicities is twice the area of the polygon divided by $4\pi$, giving (5) by Gauss–Bonnet.

Thus for a single input one can simply enumerate the gluings of at most $\lfloor(\sum_i\alpha_i+n+2)/2\rfloor$ copies **of each** target triangle. This bound does not use any lower bound on the area of a chamber. Alternatively $2n+\sum_i h_i+2$ is a safe integer bound involving no fractional-angle arithmetic. Run the test of §3 and accept if any datum and gluing passes.

## 5. A uniform width bound independent of the angles

Fix $T$. In any disk of §3 every vertex is within a computable number $R(T)$ of steps from the boundary in the 1-skeleton, **independently of the number of triangles**.

For each possible root in $T$ choose edge paths from it to every vertex, taking the trivial path to the root. For every oriented edge $ab$, the chosen path to $a$ followed by $ab$ is edge-path homotopic to the chosen path to $b$. Indeed $T$ is a sphere. Use elementary backtrack and triangle moves. One can find such a sequence by enumeration by the edge-path presentation of the fundamental group. Take $R(T)$ larger than all path lengths in all these finitely many sequences.

If a vertex of the disk were farther than $R(T)$ from the boundary, all these paths starting at its label could be lifted from that vertex, staying at interior vertices. The interior link isomorphisms give unique lifts, and the elementary moves preserve the lifted endpoints. Thus the lifted choices define a section on vertices and edges. Each target triangle also lifts on those same vertices and edges by the link isomorphism at a vertex. This gives a section of the whole sphere into the disk interior, impossible: the image is open by the link isomorphisms and closed by compactness.

Here is the bounded treewidth consequence explicitly. A tree decomposition consists of bags of vertices on a tree, covering every vertex and both ends of each edge, with the bags containing each given vertex forming a connected subtree. Add one exterior vertex joined to the boundary, forming a triangulated sphere, and take a breadth-first spanning tree from the new vertex of depth at most $R(T)+1$. The edges outside this tree give a dual spanning tree of faces: they connect the faces since any separating cut of the dual contains a primal cycle, and the edge count is right by Euler's formula. For each triangular face take as bag all three paths in the primal tree from its vertices to the root, giving at most
$$
 B=3(R(T)+2)
$$
vertices. For a vertex $v$ the relevant bags are exactly the faces incident to $v$ or its descendants. These are connected in the dual tree by induction from the leaves. In the cyclic order around $v$ the missing dual adjacencies are at tree edges. Each gap at a child is bridged by the connected set of faces of that child's subtree, leaving at most the single gap at the parent. This proves the bag condition. Forget the exterior vertex.

We use the incidence graph on the vertices, edges and triangles of the disk, with incidence recorded between all dimensions. Extend each bag to include all edges and triangles on its vertices. The new nodes occur on nonempty connected subtrees (intersections of the corresponding vertex subtrees, nonempty also for faces by construction). Hence the bag size for this graph is at most
$$
 K_0=B+\binom B2+\binom B3 .                                       \tag{6}
$$

## 6. The integer sets

We give details of how to compute $H$ to make the uniformity in (2) precise. Use finitely labeled incidence graphs. All tests of §3 except Euler characteristic and (4) can be imposed by monadic second-order logic, using variables for nodes and for subsets of nodes. Here are the specifications.

* Types (vertex, edge, face) and the target simplex of each node are finite labels. Require a connected simplicial surface with boundary: each edge has two different endpoints, each face has three different vertices and their three edges, with incidence exactly as specified, and no repeated simplex on the same vertices. Each edge has one or two incident faces. Each vertex link is a cycle or a nontrivial path; in the link, nodes are edges incident to the vertex, adjacent if in a common face there. These tests use only fixed-size incidences, degrees one and two in links, and connectedness. Connectedness of any specified graph is expressed by the absence of a nontrivial subset with no edges across the cut.
* Check target labels on every incidence and the two different target faces across each interior edge. The resulting surface is orientable and its positive boundary direction is read from the label of the incident face. Require a single boundary cycle, with the marked vertices and the sides in the indicated order: for example label boundary edges by side index, changing from $i-1$ to $i$ just at the unique corner $a_i$. Test each directed edge on its required target path. Interior link lengths and unmarked boundary fan lengths are specified finite numbers for each target label and side, checked by fixed-size counting. The corner links remain paths of unbounded length.
* Add a bit for each $i$ at every face indicating incidence with $a_i$, verified by the incidence relation. The condition of being a disk is now just $V-E+F=1$, since the surface is connected and orientable with one boundary component. Here $V,E,F$ count the respective node types, and the $n_i$ in (4) count face bits. These last constraints are linear equations on counts and $h$.

For clarity we spell out the finite-state and counting argument (the standard bounded-treewidth logic and Parikh-image principles). It avoids needing an efficient bound on the size of the resulting description.

Use $K_0$ names for active nodes of a graph. Build finite terms with the following operations, keeping the active names and their finite labels in the state:

* start empty, introduce a new labeled node with a free name, forget a name retaining the node, or insert an edge between two active nodes;
* join two graphs with the same active names and matching labels, identifying just the corresponding named nodes.

End with no active names. These terms suffice for every graph with the bag bound (6). Root its bag tree, name the vertices of a bag distinctly, and pass the common names to each child, using remaining names freely. In forming the parent graph from each child, forget vertices absent at the parent and introduce those missing from that child bag. Connectedness of occurrences guarantees that the joins identify exactly the desired nodes. Insert edges at bags containing their endpoints. Conversely each term has a bag decomposition by its active sets. Most importantly **each final node is counted once at a forget operation**, even if introduced in multiple subterms before a join.

A bottom-up finite tree automaton checks the stated logical tests. To see the construction, give set variables membership bits in the labels, matching across joins; individual variables are singleton sets, checked by forget counts capped at two. The atomic membership, equality and adjacency tests can be recorded by finite flags on those labeled nodes and edge insertions. Boolean operations use the usual product and subset determinization of bottom-up automata (complement relative to valid terms and assignments). Existential quantification guesses and forgets a bit track, with compatibility at joins as before. This proves the construction by induction on formulas.

Finally the counts of operations of accepting terms are effectively semilinear. Here is a direct description. Guess the accepting root state and give each transition, written as parent state with its ordered list of zero, one or two child states, a nonnegative integer multiplicity. For every state require the number of its parent occurrences minus child slots to equal one for the root state, zero otherwise. Require also reachability of every used state from the root state along used parent-to-child transitions; this is a finite test after choosing which multiplicities are positive.

These conditions suffice. Match slots to nodes of matching state, leaving a designated root unmatched. The result consists of a rooted tree and possibly components containing one directed cycle each, with trees hanging from them. If a cycle state occurs in the rooted tree, swap the incoming slots of that occurrence and the cycle node of the same state (the unmatched position is allowed), incorporating the cycle component. Otherwise take a path of used transitions in the state graph from the root state to a cycle state. March along the path, keeping an occurrence of the current state in the rooted tree. If the desired transition already occurs there its next child suffices. Otherwise interchange that current occurrence with a node using the desired transition outside: on a cycle this already incorporates the component; off a cycle it swaps two subtrees, leaving all cycles unchanged and providing the required next child. Thus a cycle can always be incorporated. Repeat until the term is a tree.

The resulting finite alternatives are integer linear balance equations with nonnegativity and prescribed positive support. Counting forget transitions by label, imposing Euler characteristic and (4), and projecting to $h$ gives an effective Presburger description, equivalently an effective semilinear set. Here one may use standard Presburger elimination and the [Ginsburg–Spanier semilinearity theorem](https://msp.org/pjm/1966/16-2/pjm-v16-n2-p.pdf#page=98); effectivity of conversion also follows by enumerating semilinear descriptions and testing equivalence by Presburger decidability. This proves the integer assertion without using any numerical property of a realization of $T$.

## 7. Rational linear target test for four sides

We now show exactly how to obtain the required target data by linear tests when $n=4$. Work in units of $\pi$ for spherical distances as well. Prescribe (3) and split the flags $x_i=0$ or $x_i>0$. Throughout, when normals are changed to their negatives to simplify the description, record the signs; an adjacent distance changes to its complement $1-d_i$ if exactly one sign is reversed.

First enumerate the arrangement **without** the $v_i$ by the following cases. In each rank-three construction choose either global orientation. Recall that three unit vectors are independent with prescribed mutual distances $a,b,c\in(0,1)$ exactly when
$$
 |a-b|<c<\min(a+b,2-a-b).                                        \tag{7}
$$
This follows by varying the angle between the two arcs of lengths $a,b$ at their common vertex from zero to $\pi$ in the spherical cosine rule.

**Rank one or two.** In rank one all normals are equal up to sign and all distances are zero or one accordingly. In rank two choose the normal plane as an oriented equator and write the positions of the normals as $\xi_i\in[0,2)$. The constraints $\xi_i-\xi_{i-1}=\pm d_i\bmod 2$ and any prescribed weak cyclic order of the normals and their antipodes are finite alternatives of rational linear constraints. Discard rank one here. The order determines the arrangement: the circles pass through the same two poles and the tangent directions there are obtained by quarter-turns of the normals.

**Rank three with three distinct circles.** Choose signed representatives of the three normal lines. Check all within-line distances and repeated distances for consistency, and require (7) on the three mutual distances after the chosen sign changes. Any missing distance is a free variable in $(0,1)$. These are just independent triples.

**Rank three with four distinct circles and a dependent triple.** There is just one such triple since no two normals are parallel. Cyclically order the normals so the triple is first, and reorient as necessary so the triple has a positive linear dependence. This is always possible since none of its three coefficients vanishes. If the first two consecutive distances in the triple are $a,b$, the distance between its endpoints must be $c=2-a-b\in(0,1)$: three nonparallel vectors on a great circle positively dependent have the three complementary gaps all shorter than a half-circle, and conversely. Now apply (7) to $c$ and the two required distances to the remaining fourth vector. This is necessary and sufficient: realize the triple in its plane, then take the fourth vector on either side of that plane.

**Rank three with all triples independent.** Choose signs making the unique relation positive on all four vectors. For these reoriented vectors write $a,b,c,d'$ for their four successive distances, in $(0,1)$. The exact conditions are
$$
 \begin{split}
 a+b+c+d'&>2,\\
 \max(|a-b|,|c-d'|)&<
 \min(a+b,2-a-b,c+d',2-c-d').
 \end{split}                                                      \tag{8}
$$
These inequalities give the generic pyramid already described by [Gabrielov, Proposition 5.2](https://www.math.purdue.edu/~gabriea/quad-generic.pdf#page=36), after complementing the relevant angles. Indeed, with all four distances strictly below one and their sum $S>2$, the interval condition reduces to $S-2<2\min(a,b,c,d')$. We give the following independent derivation to keep the target test self-contained. The second line in (8) is necessary by (7) on the two triangles across the diagonal from the first vector to the third. For the first line take dot products of the four vectors with a uniformly random unit vector. The expected number of cyclic changes of sign is the sum of the four distances, since the probability of opposite signs for a pair equals their distance in half-turns. Positive dependence forces at least two changes almost surely. Four changes occur with positive probability: if the relation coefficients are $\lambda_j>0$, the dot-product vectors before normalizing the random direction range over the entire hyperplane $\sum\lambda_j t_j=0$, containing $(1/\lambda_1,-1/\lambda_2,1/\lambda_3,-1/\lambda_4)$.

Conversely, choose the diagonal length just below the upper endpoint of the interval in (8), realizing the two triangles with their apices on opposite sides of the plane of the diagonal vectors. Suppose $a+b\ge c+d'$; otherwise interchange the two triangles. The upper endpoint is then $2-a-b\in(0,1)$. In the limit the first triangle lies on a great circle with three mutual distances less than one summing to two. Its apex is therefore a strictly negative linear combination of the two diagonal vectors. The other triangle either remains nondegenerate or has the same property in the limit (when the sums tie). To see positivity before the limit, combine the apices with positive weights proportional to the **other** apex's absolute height over the diagonal plane. This cancels the normal components. With weights normalized to sum to one, the result has strictly negative coordinates in the diagonal basis when sufficiently close to the endpoint: either the first weight tends to one, or both projected apices have strictly negative coordinates. This gives a positive dependence. Since the rank is three and every coefficient in the dependence is nonzero, all triples are independent.

In these rank-three cases no untested combinatorial metric constraint is hidden. For independent representatives of three lines the labeled oriented arrangement is determined up to global orientation. The same holds with a specified signed dependence for four representatives: any two such configurations are related by a nonsingular linear transformation of normals and individual **positive** scalings. Indeed choose an independent basis and match the relation coefficients by positive scalings; for a zero coefficient the independent fourth direction can be scaled freely. The inverse transpose followed by radial projection maps the corresponding circles and chosen hemispheres to one another. Allowing both determinant signs covers both orientations. These arrangements can thus be read off from fixed models: coordinate normals for three independent lines, the first two coordinate normals and the negative of their sum with a third independent coordinate for a dependent triple, and three coordinate normals and the negative of their sum for full support. Normalize and restore the chosen signs and labels.

Finally, if the adjacent circles are distinct, the corner image $v_i$ is one of their two intersections. If they agree, put the image at any vertex of that circle or in any of its open edges. Insert its antipode too. This requires just finite order choices: points in open edges may coincide or be placed in any specified order with their antipodes in the same order on opposite edges; a circle with no initial vertices can first be split at any one assigned point and its antipode. Distinct open edges have no common interior points. Retain the sector tests of §2 and subdivide as there. All choices are thus constructive, including multiple coincident corner images and smooth marked points.

All auxiliary real variables here are eliminated by linear elimination after finite case splits. Non-strict inequalities may be split into strict inequalities and equalities. This proves the rational linear assertion, and completes the criterion.
