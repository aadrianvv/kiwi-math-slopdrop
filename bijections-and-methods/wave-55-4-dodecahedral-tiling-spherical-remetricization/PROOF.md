> **ID:** `Wave 55.4` · **Category:** Requested Proof, Bijection or Algorithm
> **Field:** Discrete geometry and tilings · **Source Year:** 2023
> **Target / Source:** [Bokowski / Deza–Shtogrin (1999) — simple-incidence irregular dodecahedral tilings](https://arxiv.org/abs/math/9906035)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** [Moved to Proofs/Methods] Credits Deza–Shtogrin (1999 §3(iii)) for anticipating non-simple Euclidean dodecahedral tilings; retained contribution is the explicit spherical-remetrization proof for simple incidence (not a first verdict).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# 55.04 · The specified dodecahedral tiling of Euclidean space is impossible

**Exact target:** RavenclawPrefect, [MathOverflow 475104 (2024)](https://mathoverflow.net/questions/475104/what-tools-can-show-that-possibly-irregular-dodecahedra-do-not-fill-space), originally [Math Stack Exchange 4772622 (2023)](https://math.stackexchange.com/questions/4772622/what-tools-can-show-that-possibly-irregular-dodecahedra-do-not-fill-space). No face-to-face tiling of $`\mathbb R^3`$ by convex combinatorial dodecahedra can have the specified incidences: two cells per face, three per edge, and four per vertex. The proof does not assume congruent original tiles, find an initial patch, or use the existence of the 120-cell. It does use the stated edge incidence of three; four at each vertex alone is not being substituted for the full setup.

## An auxiliary spherical dodecahedron

The regular spherical dodecahedron of angle 120 degrees is the familiar Poincaré dodecahedron; see [Novello, da Silva, Velho and Belolipetsky](https://doi.org/10.21711/217504322021/em372). We include an explicit coordinate construction so the proof needs neither its face identification nor the 120-cell.

Let $`u_i`$ be the twelve outward unit normals to the faces of a Euclidean regular dodecahedron. Adjacent face normals are adjacent normalized vertices of an icosahedron, so their scalar product is $`a=1/\sqrt5`$. For example, the unnormalized icosahedral vertices are the cyclic coordinate permutations of $`(0,\pm1,\pm\phi)`$, where $`\phi=(1+\sqrt5)/2`$; nearest distinct vertices have normalized scalar product $`\phi/(1+\phi^2)=1/\sqrt5`$.

For $`\lambda=(1/2-a)/(1-a)\in(0,1)`$ take in $`S^3\subset\mathbb R^4`$ the intersection of hemispheres with outward normals

```math
n_i=(\sqrt{1-\lambda}\,u_i,-\sqrt\lambda).
```

It is entirely in the open hemisphere $`x_4>0`$: opposite pairs of normals first imply $`x_4\ge0`$, with equality forcing the first three coordinates to be zero. Central projection to $`x_4=1`$ gives the ordinary regular dodecahedron cut out by $`u_i\cdot y\le \sqrt{\lambda/(1-\lambda)}`$. Thus the spherical polyhedron has the same face lattice, and its face symmetries include all dihedral symmetries of a regular pentagon (the Euclidean symmetries lift to orthogonal transformations fixing the fourth axis). On adjacent facets we have $`n_i\cdot n_j=(1-\lambda)a+\lambda=1/2`$. Consequently the **interior** spherical dihedral angle is $`\arccos(-1/2)=2\pi/3`$.

## Change only the metric, not the incidence complex

Replace the metric on each tile by one copy of this spherical dodecahedron and glue pentagons using the unique vertex-preserving isometry for each prescribed combinatorial correspondence: any isomorphism of pentagonal cycles is dihedral. These identifications agree on shared edges, since segment isometries are determined by their endpoints. This replaces the Euclidean cell metrics, not the topology or the attaching maps up to the canonical facewise homeomorphisms (obtain them by barycentric subdivision).

For completeness, local finiteness need not be imposed implicitly. For a point $`x`$ of the asserted Euclidean tiling, there are at most four incident tiles. Consider their spherical tangent cones in the sphere of directions at $`x`$. All sides of these cones are paired: a full facet through $`x`$ has its opposite incident tile, also containing $`x`$. Therefore a boundary of their union cannot be in a cone's interior or in the relative interior of one of its spherical sides; any such side is filled locally on both sides. The boundary could only lie in a finite set of directions of codimension at least two on the sphere of directions. The complement of that finite set in $`S^2`$ is connected, so the closed union of cones, which has interior, must be all of $`S^2`$. The finite collection of original polytopes agrees with its cones in a sufficiently small ball about $`x`$. Hence this ball is already filled by the incident tiles, and no additional tile can meet its interior: a full-dimensional convex tile meeting the open ball would have interior points there. This gives local finiteness and shows that the cell and link topologies are the usual manifold ones.

In the new metric, interiors of tiles and faces are locally spherical, and at an edge three sectors of angle $`2\pi/3`$ give a smooth spherical edge chart. At a vertex its link is a topological $`S^2`$ tiled by spherical triangles, one for each incident tile, because dodecahedra are simple. Its triangle angles are the cell's dihedral angles. Around each vertex of the link there are three triangles and angle sum $`2\pi`$. Thus the link has no cone singularities, and is a complete simply connected spherical surface, so it is isometric to the unit round $`S^2`$. Equivalently, the four link triangles are the radial faces of a regular tetrahedron. A small spherical neighborhood of the original vertex is the radial spherical cone on this round link, hence locally a round $`S^3`$ ball; the metric there is $`dr^2+\sin^2(r)\,ds_{S^2}^2`$.

Finally the new length metric is complete: subdivide the regular spherical dodecahedral metric cells compatibly by geodesic barycentric simplices, so the entire complex has only finitely many shapes, and apply the finite-shapes completeness theorem ([Bridson–Haefliger, I.7.19](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/bridsonhaefligerx.pdf)). We have produced a complete connected Riemannian 3-manifold of constant sectional curvature $`1`$. [Bonnet–Myers](https://www.math.ntu.edu.tw/~dragon/Lecture%20Notes/DG-2020/DG-fall-2020-NTU-Ch3.pdf#page=24) makes it compact (indeed a complete simply connected such manifold is the round $`S^3`$). The underlying space is still $`\mathbb R^3`$, a contradiction.

## Scope of the argument

This supplies a systematic metric criterion: if a locally finite, face-to-face manifold complex can be remetrized with compact spherical cells drawn from finitely many isometry types, compatible face metrics, total edge angles $`2\pi`$, and topologically spherical vertex links, it is compact in dimension three. The second-dimensional analogue uses regular spherical polygons whose corner angles sum to $`2\pi`$. The specific idea of using the 120-cell combinatorics was already suggested by the question and by Achim Krause's comment on a possible covering. The argument here replaces the combinatorial extension of a covering by local spherical charts and metric completeness; those general geometric tools are standard.
