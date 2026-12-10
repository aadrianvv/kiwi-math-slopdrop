# Cushing et al. Conjecture 1.9 in diameter two

For a finite connected simple D-regular graph of diameter two,
the minimum normalized Bakry–Émery ∞-curvature is at most 1/D+1/2.
Equality holds exactly for the cocktail party graphs (a complete graph
on an even number of vertices with a perfect matching removed).
This proves the diameter-two case of [Conjecture 1.9 in Cushing et al.
(2018)](https://arxiv.org/abs/1807.02384). Their Theorem 9.1 classifies
diameter-two *Ollivier Bonnet–Myers sharp* graphs; that is a different
hypothesis than the equality statement here. Their Theorem 1.8
implies equality for every cocktail party graph. Their Lemma 10.3
also extends the inequality to Cartesian products of such factors.

## Inequality

Write N[x] for the closed neighborhood of x. For an edge xy, write
s(x,y)=|N[x]∖N[y]|=D−1−|N(x)∩N(y)|; equivalently, s(x,y) is the
number of neighbors of y outside N[x]. Equation (10.2) of the source says
`κ(x) ≤ (D+3−mean_{y∈N(x)} s(x,y))/(2D)`.

Partition vertices by equality of their closed neighborhoods, and
let t be the size of a smallest class. If x is in that class, each
of its t−1 neighbors in the class has s(x,y)=0. Every other
neighbor y has s(x,y)≥t, since the nonempty set N[x]∖N[y] is a
union of whole closed-neighborhood classes; membership in a closed
neighborhood is constant on each class by symmetry. Thus the mean of
s is at least t(D+1−t)/D≥1, because 1≤t≤D and
t(D+1−t)−D=(t−1)(D−t). A class of size D+1 would already be an
entire complete component. The curvature estimate gives the claim.

## Equality

Suppose minimum curvature equals 1/D+1/2. Then equality holds in the
preceding bound at a vertex of a smallest class, so t is 1 or D.
A class of size D cannot exist in a connected noncomplete graph:
its vertices have precisely the same single external neighbor, whose
degree D is filled by the class, so the component is K_(D+1).
Thus there is a singleton closed-neighborhood class.

At any vertex x in such a singleton, each incident edge has s≥1.
The curvature lower bound and (10.2) then force s(x,y)=1 on every
incident edge. Equivalently, each vertex of N(x) has precisely one
nonneighbor within N(x). In particular all neighbors of x are also
singletons: if y,y'∈N(x) had the same closed neighborhood, they would
have the same unique nonneighbor z in N(x), but z has just one
nonneighbor there. Any twin of a neighbor of x necessarily also lies
in N(x), because x is a singleton. By connectedness, every vertex is
a singleton and every edge has s=1. The complement of the graph
induced by any N(x) is a perfect matching; D is even.

For D≥4 choose a vertex z outside N[x]. Diameter two gives a
neighbor y of both x and z. Since s(y,z)=1 and x is not adjacent to z,
z is adjacent to every other vertex in N[y] aside from itself. The
local matching property at x gives N[y]={x,z}∪(N(x) minus the
matching partner of y). Thus z is adjacent to at least D−1 vertices
of N(x). With D≥4 there is a second common neighbor, whose matching
partner is different, so z is adjacent to all D of N(x). There
can be only one such outside vertex: each y∈N(x) has exactly
one neighbor outside N[x]. Thus all missing graph edges form a
perfect matching on N(x) plus the pair {x,z}, as claimed.

For D=2 the connected diameter-two graphs are C4 and C5. The first
is the cocktail party graph on four vertices. For C5, set f at x
to 0, at the two neighbors to +1 and −1, and at the two vertices
on the next step from those neighbors to +2 and −2 respectively.
For the unnormalized Laplacian, Γ(f)(x)=1, Γ(f) at both neighbors
is 1, and Δf vanishes at x and its neighbors. Hence Γ₂(f)(x)=0
and κ(x)≤0, also with the normalized Laplacian. This excludes C5
from equality.

Scope note. The same proof of the inequality gives min κ≤1/D+1/2
for any connected noncomplete D-regular graph regardless of its
diameter; it is the conjectured sharp value when L=2. This does not
settle 3≤L<D, which is not covered by the original normalized
Bonnet–Myers bound 2/L. A current exact-scope search located the
source's special cases and a later author thesis, not this full
diameter-two argument; no absolute priority claim is made.
