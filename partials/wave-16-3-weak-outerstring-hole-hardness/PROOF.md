> **ID:** `Wave 16.3` · **Category:** Partial Theorem
> **Field:** Graphs, algorithms and games · **Source Year:** 2024
> **Target / Source:** [Barish (2024)](https://www.cccg.ca/proceedings/2024/CCCG_2024_proceedings.pdf#page=180)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay_weak_outerstring_hardness.py`](checks/replay_weak_outerstring_hardness.py)) · Lean 4 not started
> **Supporting Proofs:** [`supporting/WEAK-OUTERSTRING-XP.md`](supporting/WEAK-OUTERSTRING-XP.md)
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# The number of holes is a W[1]-hard parameter for weak-outerstring independent set

**Theorem.** Given a polygonal domain with $`h`$ holes and an explicit
rational polygonal representation by Jordan strings, each having exactly
one boundary contact, at an endpoint, deciding whether there are $`k`$
pairwise disjoint strings is W[1]-hard parameterized by $`h`$, even by
$`h+k`$. All holes can be axis-parallel squares and the outer boundary
an axis-parallel rectangle. This gives a negative conditional answer
to [Barish's CCCG 2024 FPT question](https://www.cccg.ca/proceedings/2024/CCCG_2024_proceedings.pdf#page=180):
in the usual parameterized computational model no FPT algorithm exists
unless FPT = W[1]. It is not an unconditional separation, and makes no
claim for nonstandard real machines with extra computational primitives.
The companion WEAK-OUTERSTRING-XP.md gives a matching qualitative
distinction: polynomial for each fixed number of holes, for the full
model including arbitrary boundary contacts.

## Reduction from unit disks

Start with the W[1]-hard, geometrically given unit-disk independent set
problem parameterized by desired size $`k`$, on rational centers
([Marx, Theorem 2](https://www.cs.bme.hu/~dmarx/papers/marx-esa2005.pdf)).
Use the half-open axis-parallel unit grid for assignment of centers.
Color its cells by both indices modulo four. Any two centers in
distinct cells of one color have distance at least three, so if more
than $`16(k-1)`$ cells are occupied, output a fixed yes-instance.
Otherwise use at most $`16(k-1)`$ holes, one per occupied cell, as
follows. Write $`H`$ for the disk intersection graph.

Replace each disk centered at $`u`$ by a rational convex polygon $`K_u`$
with polynomially many vertices, such that adjacent pairs intersect in
interior points and nonadjacent pairs are disjoint, and the center
of its grid cell lies in its interior. To construct it, include
the grid cell center and the midpoint $`(u+v)/2`$ for each neighboring
disk $`v`$, and take the convex hull of tiny rational axis-parallel squares
centered at all these points. All centers used lie in the closed disk
of radius 1 about $`u`$; the cell center is actually within
$`\sqrt2/2`$ of $`u`$. Choose the squares small enough that the hull
is in the radius-$`(1+\epsilon)`$ disk about $`u`$, where twice
$`\epsilon`$ is less than the minimum positive gap of a nonedge.
Such a rational $`\epsilon`$ with polynomial bit length can be obtained
directly from the smallest positive squared-distance gap above 4
(or any constant if there are no nonedges).

For each cell choose a distinct rational point near its center in
the common interior of all its polygons; this becomes the center
of its hole. For every edge $`uv`$ choose a distinct rational point in
$`\mathrm{int}(K_u)\cap\mathrm{int}(K_v)`$; this is its
intersection mark. Choose all these points off the finitely many
polygon boundary lines (and off previous points). This is effective
with polynomial bit length, e.g. by selecting from a sufficiently
fine finite polynomial-size grid in each readily available open
rational square. Around all chosen points take mutually disjoint small
closed rational axis-parallel squares, each wholly inside or disjoint
from each $`K_u`$. This is possible by positive feature separation;
one may use a common rational side length with polynomial bit length.
Cell squares are actual holes in the output domain. Edge squares are
temporary private construction areas and are **not** holes in the
output. Choose a bounding rectangle containing everything in its
interior.

## Turning each disk polygon into a singly anchored string

For each $`u`$, work in $`K_u`$ with all small squares inside it
temporarily removed. This is a connected polygonal domain with
disjoint interior holes; $`u`$'s assigned cell square and all its
edge squares are among them. Designate an anchor at a point in the
interior of a side of its cell square, distinct for every disk of
that cell. Also designate one port on the boundary of each of its
edge squares. Form a polynomial-size embedded polygonal tree that
has those terminals as leaves and that otherwise lies in the
interior of the holed $`K_u`$. For example triangulate the holed
polygon with the ports included as boundary vertices, use a small
rational stub from each port into an incident triangle, and use
the connected triangle dual realized by segments from face
barycenters to interior edge midpoints. Subdivide any incidental
coincidences in the roadmap. A spanning tree rooted at the anchor,
pruned of unnecessary leaves, has the
desired properties. Inside each assigned edge square extend its
port by the straight segment to the center of the square, so the
prescribed mark now lies at a tree leaf. The tree no longer reaches
any real boundary except at the assigned anchor. It is not necessary
to avoid other disks' trees, since all trees lie in their own $`K_u`$.

Use the boundary of a thin polygonal regular neighborhood of this
tree. Clip the neighborhood at each prescribed mark, perpendicular
to its leaf edge and passing through the mark. Thus its boundary
is still a Jordan curve and includes every prescribed mark. Clip
at the anchor by the line of the side of the actual hole, yielding
a short cap along that side. Open the Jordan curve along this cap
and slightly shorten one open end; the other is its unique contact
with the actual hole. Sufficiently small widths keep the tube
in $`K_u`$ and away from every real hole except the desired cap,
and preserve all marks. The regular neighborhood is a disk by the
leaf-strip construction for a tree. It and its modified boundary
can be built with rational polygonal vertex boxes and edge strips,
choosing their widths below every positive separation of nonincident
features and choosing local connectors at vertices below the angular
gap to other branches. Polynomial precision suffices for all
finite rational comparisons, and the number of segments is
polynomial. This construction is local to each tree; in particular
it imposes no general-position assumption on intersections with
other strings.

Each resulting arc lies in $`K_u`$, so a nonedge remains a nonedge.
Each edge $`uv`$ is realized by their common prescribed mark, since
both neighborhood boundaries retain it when opened at their
respective real-hole anchors. Thus the representation has intersection
graph exactly $`H`$. Keep the requested independent set size $`k`$
unchanged. The construction is polynomial with $`h\le 16(k-1)`$,
which proves the parameterized hardness claim.

## Scope audit
Marx's geometric independent-set hardness and the conversion of
connected sets to strings by thin neighborhoods are prior ingredients;
the contribution is the bounded-hole anchor construction that
preserves the graph. The claim is about supplied representations
and optimization or decision, not graph recognition. Search by
Barish, the quoted question, weak outerstring terminology, and hole
parameter did not locate the same reduction. Priority remains
provisional. The XP upper bound is included with separate proof.
