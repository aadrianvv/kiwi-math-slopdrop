# A fixed-hole XP algorithm for weak outerstrings

**Partial result.** Given a polygonal domain $`P`$ with $`h`$ holes and an
intersection representation by Jordan polygonal arcs, each touching at
least one boundary component at any point, a maximum-weight independent
set is computable in time $`N^{O(h+1)}`$ on a real RAM with square roots.
Here $`N`$ counts all boundary and arc segments. This is a fixed-$`h`$
polynomial algorithm for the model in
[Barish's CCCG 2024 question](https://www.cccg.ca/proceedings/2024/CCCG_2024_proceedings.pdf#page=180),
not an FPT algorithm when $`h`$ is the parameter.

**Cut enumeration.**
Fix an optimal set of pairwise disjoint arcs as a witness, not available
to the algorithm. The union of these arcs and the boundary of $`P`$
has at most $`h+1`$ components $`C_i`$, and every component contains
a boundary component. First choose at most $`h`$ witness arcs to force,
by choosing any optimum arc that meets two or more current clusters of
the boundary components and merging those clusters. Stop when no such
arc exists. Then clusters correspond to the components $`C_i`$ of the
union with all optimum arcs. The additional arcs are not guessed by the
algorithm; they are used only in the existence proof for the cuts below.
Choose a globally shortest segment $`xy`$ connecting distinct current
clusters, taking the minimum over their unions of the original compact
$`C_i`$'s (ignore segments chosen in earlier rounds when measuring).
Its interior meets no $`C_i`$: a hit in the cluster of $`x`$ gives a
strictly shorter segment to $`y`$, and a hit outside the cluster of $`x`$
gives a strictly shorter segment to $`x`$.
It lies in $`P`$, since a segment avoiding the boundary in its
interior cannot run through a complementary component and end at a
different boundary component or at an arc interior. Merge the two
clusters and repeat for at most $`h`$ bridges. Bridges are allowed to intersect
one another; their union with the obstacles is still planar when
subdivided at the intersections.

For two point-or-segment features in disjoint components, a shortest
connector can be chosen to have at least one vertex endpoint. Indeed if
both closest points are interior to segments, the segments are parallel,
and one may slide the connector until a vertex is reached. Hence every
bridge can be chosen among $`O(N^2)`$ input vertex–vertex segments and
input vertex–segment perpendicular projections. Choose the shorter (or
either equal) candidate if there are ties. There are at most $`2h`$
optimal arcs containing a bridge endpoint; force these arcs into the
solution. The union $`K`$ of the boundary, forced arcs, and bridges
is connected: all original clusters are connected through the bridges,
and a bridge endpoint on a forced arc has a path on that arc to its root
on the boundary. Removing the unforced optimal arcs therefore does not
destroy the connection among the boundary components.

**Algorithm and completeness.**
Enumerate at most $`h`$ bridges from the finite candidate list and up to $`3h`$
forced arcs from the input. Discard if $`K`$ is not connected, a bridge
escapes the domain, or two forced arcs intersect. Remove each remaining
arc which touches a bridge or forced arc. Any unforced optimal arc
survives the witness guess, including endpoint tangencies, because
hypothetical shortest bridges avoid the interiors of the original
obstacle components and all their endpoint arcs were forced.
All surviving arcs have positive distance from the finite collection of
cut features (bridges plus forced arcs). Thicken this cut set by an
arbitrarily thin polygonal regular neighborhood inside the domain,
keeping the original boundary unchanged away from the neighborhood.
This can be done in polynomial time by subdividing the embedded graph
at crossings and boundary contacts, placing disjoint sufficiently small
vertex polygons and sufficiently thin disjoint strips along the open
edges. Widths can be chosen smaller than the positive separations of
every pair of disjoint segments and far enough from retained arcs; at
vertices choose strips narrower than the angle between successive incident
edges times the chosen radius. Using closed strips and vertex polygons
unions articulations rather than leaving boundary pinches. Each remaining
component is a topological disk: embed $`K`$ in the sphere, take its small
connected regular neighborhood, and note the complementary components
of a connected planar regular neighborhood are disks, one per boundary
cycle. The components outside $`P`$ correspond to the exterior and
original hole interiors and are ignored. Every surviving arc still
touches its inherited original boundary: all cuts have positive
distance from it. The disks have polynomially many polygonal edges.
Normalize the representations by the lemma below, then apply
[the standard outerstring algorithm](https://doi.org/10.1016/j.comgeo.2016.05.001)
to each disk and add the forced weights. Distinct disks have no
intersecting surviving arcs. The witness guess produces an optimal value,
and no guess can exceed it.

**Polynomial normalization lemma.** Given polygonal Jordan arcs in a
simple polygonal disk, each touching its boundary, construct an
equivalent singly anchored representation of polynomial size. The
topological equivalence is prior
([Janson–Uzzell, Lemma A.2](https://www2.math.uu.se/~svantejs/papers/sj291.pdf#page=18));
the following bounds the size for polygonal input.

Triangulate the disk using its original boundary vertices. Draw the
same triangulation on a strictly convex polygon with equally ordered
vertices and map triangles affinely, splitting arcs where they cross
triangulation edges. Choose a boundary point $`p_i`$ on each image
arc $`A_i`$. Extend a short straight stub outward from $`p_i`$ to a
slightly expanded homothetic polygon boundary. Choose distinct nearby
endpoints when anchors coincide by using outward directions in a small
angular interval. Such stubs have positive clearance from every original
nonneighbor for sufficiently small expansion, and never enter the
interior of the original convex polygon.

For each adjacent pair choose a common point $`q_{ij}`$ by segment
intersection and add a short transverse stub from $`q_{ij}`$ to one
new common mark $`p_{ij}`$. Choose the directions not to follow any
incident input segment; at a repeated $`q`$ use distinct directions,
and at different $`q`$'s use disjoint small neighborhoods. At a boundary
$`q`$ choose a direction into the original convex polygon, so that
the stub avoids the outward anchor extensions except at their bases.
The union of an input arc and its own stubs is therefore an embedded
tree whose prescribed shared marks are leaves. Keep the lengths
smaller than the positive separations between nonadjacent original
arcs; their trees remain disjoint.

Take each tree separately and form the boundary of its thin polygonal
regular neighborhood, clipped transversely at every shared leaf
$`p_{ij}`$ so the boundary passes through the leaf, and clipped by the
expanded convex disk at its outward anchor leaf. The boundary of a
regular neighborhood of a tree is one Jordan curve, as follows also by
successively attaching leaf strips. Open the Jordan curve along its
small cap at the convex boundary and shorten one end slightly, leaving
only the other endpoint on the boundary. All neighboring new arcs
intersect at their common mark; nonneighbors do not intersect because
their neighborhoods are disjoint. Widths and sizes of neighborhoods
can all be chosen by polynomially many comparisons of incidences,
angles, and positive feature separations. There are quadratically many
stubs and a polynomial subdivision, so the construction and output
have polynomial size.

**Limits and novelty.** Candidate cuts number $`N^{O(h)}`$, since their
endpoints are not determined without knowing an optimal solution and
the above algorithm explicitly enumerates them. No FPT implication,
no recognition claim,
and no assertion of a full answer. A targeted literature search found
the established disk DP, but not this exact XP reduction. Need check
whether related multiple-face outerstring algorithms provide the same
bound. Recognition of strict outerstring graphs is
NP-hard even at h=0, cited as prior by the GD 2024 and 2026 constrained
outerstring papers; do not claim that as a new result.
