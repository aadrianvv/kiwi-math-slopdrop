# Five-point lattice Helly numbers: exact value 37 in dimension four

Let g_d(5) denote the most vertices of a lattice polytope in ℝ^d with
exactly five nonvertex lattice points. Then
`g_d(5) ≤ 2^(d+1)+5` for every d, and equality holds in dimension four.
In particular `c(ℤ⁴,5)=37`. The latter follows from Theorems 2 and 5 of
[Averkov et al.](https://arxiv.org/abs/1602.07839):
`c(ℤ⁴,5)=max(c(ℤ⁴,4)−1,g_4(5))=max(31,37)`.
The already known planar value is 7 (their Figure 3), not part of this claim.

## Upper bound: all dimensions

Let X be the five nonvertex lattice points, and let V_r be the vertices in
parity class r (classes are in ℤ^d/2ℤ^d). Each same-parity pair of vertices
has its midpoint in X. A class has at most four vertices: order any s
vertices by a generic linear functional; the pairs consisting of the first
point with each other, followed by pairs of the last with all but the first
and itself, give 2s−3 distinct midpoints. A class with four vertices must
be a parallelogram, since two disjoint pairs must share a midpoint and
there are six pairs. Its other four midpoints form a parallelogram with the
shared midpoint as center. Therefore X is exactly those four points plus
the center, and determines the four outer vertices uniquely: add two
adjacent side midpoints and subtract the center. In particular at most
one class has size four. In this scenario X represents at most three
parities, because opposite side midpoints have the same parity.

Three vertices in a class form a triangle (vertices of a convex set cannot
be collinear in threes). Their noncollinear midpoint triple is in X,
and the parity of the outer vertices is the XOR (sum mod 2) of its three
midpoints. Thus class sizes beyond the baseline two are possible only
in these XOR signatures. Write h for the number of parities represented
by X.

**Explicit check for $`h \le 2`$.** For any three vertices in the same parity class, the XOR of their three midpoint parity signatures equals the vertices' own parity. When $`X`$ occupies at most two parity classes ($`h \le 2`$), that XOR must equal one of those two signatures, so at most two parity classes can contain three vertices. Moreover, a four-vertex class forces $`X`$ to consist of the four side midpoints and center of a parallelogram, which necessarily uses **three** parity classes: if the center and an adjacent pair of side midpoints did not have pairwise distinct parities, an additional lattice midpoint would belong to $`X`$, contradicting $`|X|=5`$. Hence when $`h \le 2`$, no class has size four and at most two classes have size three (surplus at most $`2`$, giving at most $`16 + 2 = 18`$ vertices in $`\mathbb{R}^3`$ and at most $`2^{d+1}+2 \le 2^{d+1}+5`$ in general).

* **$`h \le 3`$ (and $`h = 3`$ in particular).** XORs of three signatures, allowing repetition, lie in the at
  most three given signatures and possibly the XOR of all three.
  Thus there are at most four classes of size ≥3, and at most one extra
  unit for a class of size four. This gives a surplus of at most five.

* **h=4, affine rank ≤2 over 𝔽₂.** All XORs lie in the same four-element
  affine plane and no size-four class is possible. The surplus is at most
  four.

* **h=4, affine rank 3.** Let a,b be the two points in the repeated parity r,
  let c=(a+b)/2∈X, and call the other points d,e. The point c has a
  different parity from r because only one parity is repeated, and d,e
  cannot lie on the line through a,b: an affine lattice line has at most
  two parities. Four XOR signatures come from triples of distinct
  parities. Triples with the repeated parity can have only the additional
  signatures of d and e, because {a,b,c} is collinear and cannot be a
  midpoint triangle. Hence there are at most six classes of size three.
  The class r has at most one vertex. Indeed, any vertex u of parity r
  on the line must be outside [a,b] (a,b are nonvertices), and its midpoint
  with the closer endpoint would lie outside [a,b] but on that line,
  contradicting that X meets the line only at a,b,c. Any such u off the
  line must have its two midpoints with a,b equal, in the forced order,
  to d,e; there is at most one u. This deficit of one gives surplus ≤5.

* **h=5.** The five signatures are distinct, so X has no collinear
  triple: if it did, lattice convexity of X on the line would give
  three consecutive lattice points in X with a repeated parity.
  Here lattice convexity holds because a convex combination of nonvertices
  cannot be a vertex of P. A class r equal to the parity of w∈X can contain
  two vertices u,v only if X contains a parallelogram through w. Indeed,
  if u,v,w are collinear, the three pairwise midpoints belong to X; they
  would give a collinear triple there. If not, the four distinct points
  w, (u+w)/2, (v+w)/2, (u+v)/2 are a parallelogram.

  If there is no parallelogram, the five classes of X each incur a
  deficit of at least one, and the ten midpoint triples give at most ten
  classes of size three, so the surplus is ≤5. Otherwise the parities
  of the four parallelogram vertices sum to zero. There is only one
  zero-XOR four-subset: two different four-subsets of five would force
  their distinct omitted signatures to agree. Thus every parallelogram
  uses the same four points, and their cyclic order determines opposites
  uniquely. A class of one of these four points w can have at most two
  vertices: every pair would have the same midpoint (the vertex of
  that parallelogram opposite w). The fifth class has at most one vertex.
  All XOR triple signatures lie in an affine 3-space (the four-point
  parity plane plus the fifth point), so at most the three classes
  outside the five signatures of X can have size three. The bound follows
  in this case too.

Add the excesses and guaranteed deficits to baseline 2·2^d.
This proves the upper bound without assuming that X spans the dimension.

## Sharp four-dimensional construction

Work in the affine lattice H={x∈ℤ⁵: sum x_i=1}, which is integrally
affine-isomorphic to ℤ⁴ by dropping the last coordinate. Use indices
i mod 5 and standard coordinate vectors e_i. Take the convex hull of:

* all thirty vectors e_i+e_j−e_k with i,j,k distinct and {i,j} unordered;
* the two ±1 vectors with exactly two negative coordinates, on disjoint
  negative pairs {0,1} and {2,3};
* five vectors Y_i=2e_(i+1)−e_i, one for each i.

Every generator is a vertex. Each Y_i uniquely maximizes coordinate i+1
with value 2. Each ±1 vector is extreme: both have their two negative
coordinates at the minimum value −1, and every generator except the two
±1 vectors has just one negative coordinate. Only the indicated ±1 vector
has the indicated negative pair. For G=e_i+e_j−e_k, first restrict to
the face x_k=−1, then to the face x_i+x_j=2 (the sum never exceeds 2 on
the generators). On this smaller face, there is at most one Y generator
because its sole negative coordinate must be k. There is also at most one
±1 generator because their negative pairs are disjoint. If such a ±1
generator occurs, it has a +1 outside {i,j,k}, where both G and any
Y generator on this face have zero; its weight must be zero in a convex
representation of G. The lone possible Y is not G. This proves G extreme.

The hull has no other lattice points except the five e_i. Indeed all
coordinates are ≥−1. If a coordinate of a lattice point reaches ≥2, then
it equals 2 and the point is the unique corresponding Y_i. Otherwise
each coordinate is −1,0,1 and the coordinate sum is 1. The only possible
types are e_i, the thirty G vectors, and ±1 vectors with three positives.
The latter must be one of the chosen two: having both specific negative
coordinates equal to −1 forces every generator in a convex representation
to have those two negative coordinates, leaving just that chosen vector
if any. Finally each e_i is a midpoint of two opposite choices
e_i+e_j−e_k and e_i+e_k−e_j, hence a nonvertex lattice point. The
construction has precisely 37 vertices and five nonvertices.

Prior work: [Dong, Paper 28](https://github.com/Horace-Maxwell/ai4math-results/blob/6334a95f2e0c2396f492f3476c1d4ce80e4106ab/papers/quantitative-helly-five/note.tex) already gives the value 37. This witness differs from his; see the [comparison](../PROOF.md#prior-work-and-what-is-distinct-here).
