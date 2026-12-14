# The colored strong Lefschetz conjecture fails for balanced simplicial 4-polytopes

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r431.md). This is not peer review or formal verification.

Proposed counterexample, pending external review.

**Theorem.** For every $m\ge6$ there is a balanced simplicial 4-polytope with
$$
 N=2^m,\qquad M=(m-2)2^{m-2}
$$
vertices of the following two kinds: $N$ vertices in three colors and $M$ vertices in the fourth color. For its colored Artinian reduction $A$, every linear form $\ell$ satisfies
$$
 \dim\ker(\ell^2:A_1\longrightarrow A_3)\ \ge\ M-N+2.
$$
In particular the proposed colored strong Lefschetz property fails in characteristic zero, already with $64+64$ vertices.

This refutes [Cook II–Juhnke-Kubitzke–Murai–Nevo, Conjecture 1.3](https://arxiv.org/pdf/1606.02028#page=3) (2016; [published 2018](https://doi.org/10.1216/RMJ-2018-48-3-769), also [author version, p. 4](https://s-murai.w.waseda.jp/papers/Balanced3Polytope.pdf#page=4)), including the narrower polytopal alternative. Their Theorem 1.1 gives a positive answer for simplicial 2-spheres in characteristic zero; their negative examples for $(2,1)$-balanced complexes concern a different coloring convention. Here each facet is completely rainbow.

## 1. The dimension obstruction

Recall the [colored parameters in the question](https://arxiv.org/pdf/1606.02028#page=2). For a balanced simplicial $(d-1)$-sphere $\Delta$ with a proper $d$-coloring, let
$$
 A=\mathbb K[\Delta]/(\theta_1,\ldots,\theta_d),\qquad
 \theta_i=\sum_{v:\,\mathrm{color}(v)=i} X_v .
$$
These are parameters since they restrict to a basis on every facet. One could also use arbitrary nonzero coefficients within each color, by diagonal rescaling. For a sphere, proper $d$-colorings agree up to color permutation: fixing one facet propagates the colors across each ridge, and the facet adjacency graph is connected.

If a color has $M$ vertices and the remaining colors have $N$ in all, the span $U$ of that color in $A_1$ has dimension $M-1$, and $\dim(A_1/U)=N-(d-1)$. We have $U^2=0$: different vertices of the color give nonedges, and multiplying the corresponding parameter by a vertex variable kills its square as well.

By the face-ring theorem for spheres, $A$ is Artinian Gorenstein with socle degree $d$. Thus multiplication by $\ell^{d-2}:A_1\to A_{d-1}$ identifies under perfect pairing with the bilinear form
$$
 (a,b)\longmapsto \deg(a b\ell^{d-2}).
$$
On $U$ this induces a map into $(A_1/U)^*$, since $U^2=0$. The kernel therefore has dimension at least $M-N+d-2$. A strictly positive bound precludes strong Lefschetz. This argument uses the prescribed colored parameters, **not** generic unconstrained parameters.

## 2. A large color class from a cubical polytope

Use [Joswig–Ziegler, *Neighborly cubical polytopes*, §1](https://arxiv.org/pdf/math/9812033#page=2): there is a convex cubical 4-polytope $P$ whose graph is the $m$-cube graph. Label its vertices by binary words of length $m$. It has $N=2^m$ vertices and $mN/2$ edges. Each cubical facet has six quadrilateral faces, shared two facets to a face. Therefore $f_2=3 f_3$, and Euler's formula on the 3-sphere yields
$$
 f_3=\frac{mN/2-N}{2}=(m-2)2^{m-2}=M .
$$

First describe a triangulation of the boundary. Add a new vertex for every cubical facet. On each old quadrilateral, take the diagonal joining the vertices of lowest and highest Hamming weight. Indeed a 4-cycle in the cube graph toggles two bits alternately (each toggled coordinate must occur an even number of times, with no immediate reversal), so the four weights are $s,s+1,s+1,s+2$. This triangulation of each quadrilateral is common to its two incident cubes. Cone the triangulated boundary of each cube to its new vertex. The old vertices colored by Hamming weight modulo 3 give three distinct colors on each resulting triangle of a quadrilateral, and all the new vertices may be given one fourth color. This already gives a balanced simplicial 3-sphere. We next verify convex realizability.

## 3. Realizing the prescribed diagonals

Stack a point beyond each original cube in turn, keeping it strictly beneath all other then-current facets. Such a choice is available by moving a sufficiently short distance outwards from a relative interior point of the chosen facet. In each step all other facets remain, while the chosen facet is replaced by pyramids from the new point over its ridges. Indeed the visible region is the single chosen facet, so the new supporting facets through the added point are exactly the cones over its horizon ridges. In particular this does not interfere with stacking the remaining original cubes. After all $M$ steps every facet is a pyramid with quadrilateral base and one new apex.

Place the origin in the interior. Leave the new apices fixed, and move each old vertex $u$ to
$$
 u'=\frac{u}{1-\epsilon_u},\qquad
 \epsilon_u=t^{m+1-\mathrm{wt}(u)},\qquad 0<t<1 .
$$
We verify that every sufficiently small $t$ works.

Fix one of the pyramid facets, with apex $z$ and base $A,B,D,C$ in cyclic order, the weights of $A,D$ minimal and maximal respectively. Its convex quadrilateral admits a relation
$$
 \alpha A+\delta D=\beta B+\gamma C,\qquad
 \alpha+\delta=\beta+\gamma=1,\qquad
 \alpha,\beta,\gamma,\delta>0
$$
by intersecting the diagonals. The linear functional $L_t$ taking value 1 at $A',B',D',z$ exists uniquely and varies continuously near zero: at zero the four points are affinely independent in a supporting hyperplane not through the origin, hence linearly independent. At zero all vertices outside the pyramid are strictly below level 1, so this remains true after the perturbation. On its remaining vertex we have
$$
 L_t(C')<1
 \iff \alpha\epsilon_A+\delta\epsilon_D>\beta\epsilon_B+\gamma\epsilon_C .
$$
Indeed apply $L_t$ to the diagonal relation, using $L_t(u)=1-\epsilon_u$ for $u=A,B,D$. The inequality reduces to
$$
 \alpha t^2+\delta>t,
$$
which holds for $0<t<\delta$. The same calculation applies to the tetrahedron through $A',C',D',z$, exchanging $B$ and $C$. Choose $t$ sufficiently small simultaneously for the finitely many pyramids and the strict inequalities at outside vertices. Thus all tetrahedra in the proposed triangulation are facets of the perturbed polytope.

They exhaust the facets: their abstract triangulation is a closed 3-sphere, so every triangular ridge already has both its incident facets. The full polytope's facet adjacency graph is connected. Hence no additional facets occur. This proves the claimed convex realization. With $d=4$, §1 now gives the theorem.

## 4. Consequences and scope

* The same obstruction produces examples for every polytope dimension $d\ge4$. Take $d-4$ successive bipyramids, each introducing a new color on its two apices, and choose $m$ large enough that $M-N+2-(d-4)>0$. Bipyramiding realizes a suspension of the boundary and preserves simpliciality.
* Even the colored **weak** Lefschetz property can fail. For the first bipyramid, the colored algebra is $A[y]/(y^2)$, by eliminating one of the two new variables using their sum. For $\ell\in A_1$ choose $0\ne u\in A_1$ with $\ell^2 u=0$. For $c\ne0$, the nonzero degree-two class $\ell u-cyu$ is killed by $\ell+cy$. The middle multiplication from degree two to degree three is square by Gorenstein duality; it remains singular at $c=0$ by polynomiality over any field of characteristic zero.
* Over $\mathbb C$ this also gives a negative answer to [Holleben, Question 7.1](https://arxiv.org/pdf/2510.10884#page=23) ([published version](https://doi.org/10.1112/jlms.70632)): the colored system is $2$-unexpected by his Theorem 4.5. This does not address the separate universal system of elementary symmetric parameters.
* There is no conflict with [Oba, Theorem 1.1](https://arxiv.org/pdf/2408.17110#page=2). That is a **multigraded** Lefschetz statement with source multidegrees $\mathbf b\le\mathbf a/2$ coordinatewise. For completely balanced coloring $\mathbf a=(1,\ldots,1)$ this condition leaves only multidegree zero. The obstruction above concerns the ordinary total-degree maps after the colored reduction.
