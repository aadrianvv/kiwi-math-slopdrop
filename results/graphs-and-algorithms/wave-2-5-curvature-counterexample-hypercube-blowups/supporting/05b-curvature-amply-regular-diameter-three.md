# The curvature conjecture for every amply regular graph of diameter three

**Partial result.** A connected amply regular graph of valency k and diameter
three satisfies min normalized Bakry–Émery ∞-curvature ≤ 1/k+1/3.
The proof handles the full amply regular class in this diameter, not
arbitrary regular graphs of diameter three. No priority determination.
Baseline: [Cushing et al., Conjecture 1.9 and (10.2)](https://arxiv.org/abs/1807.02384).
Write λ for common neighbors at distance one and μ for common neighbors at
distance two. Eq. (10.2) gives the upper bound (λ+4)/(2k), so we are
done whenever λ≤2k/3−2. The normalized Bonnet–Myers bound covers k≤3.

## 1. A three-edge geodesic confines possible exceptions

Take a geodesic u-a-b-v with endpoints at distance three. The closed
neighborhoods N[u],N[v] are disjoint. The sets
  X=N[a]∩N[u], Y=N[a]∩N[v], Z=N[a]∩N[b]
have sizes λ+2, μ, λ+2, respectively. X and Y are disjoint, and
|X∩Z|≤|N[u]∩N[b]|=μ. Hence
                  λ≤k−μ−1,  2λ≤k+μ−3.                 (2)
Writing k modulo three, the only integer cases where (2) permits
λ>2k/3−2 are
  (k,λ,μ)=(3t+1,2t−1,t), (3t+1,2t−1,t+1),
                (3t+2,2t,t+1)
with t≥1. For example, this follows by combining μ≥2λ−k+3 and
μ≤k−λ−1, then testing the sole integer λ above the threshold.

In the first and third rows, μ−1=2(λ+1)−k. This is equality in the
two-vertex case of the Koolen–Park bound. The maximum in that bound
equals this value, as every term is bounded by μ−1 by
[Gavrilyuk, Prop. 4.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r125/pdf).
With μ>1, his Theorem 4.2 restricts equality to the icosahedron,
Doro graph, or Conway–Smith graph. Their arrays in §3 show only the
icosahedron is in these rows. If μ=1 with k>3 in these rows, the only
possibility is (4,1,1); its local graph is two disjoint edges and its
normalized curvature is negative by the local formula below.
For the icosahedron, (k,λ,μ)=(5,2,2), and the local graph is C5.
The local spectral formula of
[Chen–Liu–Zhang et al., 2026, Eq. (23)](https://arxiv.org/abs/2610.36620)
says the transverse unnormalized curvature eigenvalue at a local
adjacency eigenvalue θ is
    (λ+4)/2 + [(μ−2)k − 2θ(λ−θ)]/μ.
At θ=(√5−1)/2 the resulting normalized curvature bound is
(11−3√5)/10 < 1/5+1/3. In (4,1,1) take the transverse local
eigenvalue θ=1 from the two components: the unnormalized bound is
5/2−4<0. Both satisfy the conjectured bound.

## 2. Eliminate the remaining row by an antipodal obstruction

Assume (k,λ,μ)=(3t+1,2t−1,t+1). For t=1 the diameter bound in
[Chen et al., Theorem 3.2](https://arxiv.org/abs/2610.36620)
for μ=λ+1>1 gives L≤floor(8/3)=2, contradicting diameter three.
Let t>1.

At the endpoint u, put A=N(u) and B=S₂(u). The bipartite incidence
graph between A and B is μ-regular on both sides: each A vertex has
k−λ−1=μ neighbors in B, and each B vertex has μ in A.
In particular |A|=|B|=k and every bipartite component has at least
μ vertices on each side. As 3μ>k there are at most two components.

Let A'=A∩S₂(v), B'=B∩N(v). An edge between A and B meeting either
A' or B' meets both. Indeed an a∈A' has μ neighbors in N(v), and
these must all be in B (none can be in A, in N[u], or at distance
three from u); this exhausts its μ neighbors in B. Conversely
b∈B' has its μ neighbors in A all at distance two from v, since
N[u] and N[v] are disjoint. Thus (A',B') is a union of whole
components, nonempty by the chosen geodesic.

Suppose this union is proper. There are exactly two components
and only one is included. For any w∈A\A' and b∈B', the vertices
w,b are nonadjacent. Because λ+2+μ=k+1, the closed neighborhoods
N[b]∩N[v] (size λ+2) and N[b]∩N[u] (size μ) exhaust N[b].
The neighbors of w outside N[u] belong to B\B', which is disjoint
from N[v]. Thus the common neighbors of w and b all lie in A',
specifically among b's μ incident A' neighbors. If w is adjacent
to any one of these neighbors, w and b are at distance two,
so w must be adjacent to all μ of them. Connectivity of the
included bipartite component then shows w is either complete
or anticomplete to A'.

Let W be the set of outside A-vertices complete to A'. It is
nonempty: otherwise the local λ-regular graph on A is disconnected
across the two parts, each needing at least λ+1=2t vertices,
although 4t>k. Fix w∈W and c∈A'. The edge wc has no common
neighbor in B, as their incidence components differ. In the
local graph on A it therefore has λ−1 common neighbors (u is
the remaining one). Write s=|A'| and w₀=|W|. Every c∈A' has
local internal degree λ−w₀ (not s−1 in general). Thus the number
of local common neighbors of w and c is
          (λ−w₀)+|N(w)∩W| .
Equality to λ−1 forces |N(w)∩W|=w₀−1: so W is a clique.
Also w has total outside-A' local degree λ−s. Hence
          |N(w)∩(A∖(A'∪W))| = λ−s−w₀+1 =: r₀.
For c∈A' its internal degree λ−w₀ cannot exceed s−1, so r₀≤0.
As r₀ counts neighbors, r₀=0. Thus W has no local edges to the anticomplete outside
vertices. Such a vertex would need λ+1=2t vertices in its own
part. But A\A' has size at most k−μ=2t, and W is nonempty.
So W is all of A\A'.

Now A' is complete to its outside of size at least μ, and
its internal degree is λ−(k−s)<s−1, so it has a nonadjacent
pair. That pair already shares the root u and all outside
vertices: at least μ+1 common neighbors. Contradiction.

We conclude B'=B, hence N(v)=B. Each b∈B has all its neighbors
in N[u]∪N[v] by the same count above; thus v is the unique
vertex at distance three from u (any other has a neighbor
in B). The graph has 2k+2 vertices. At every root the first
and second spheres have size k, so every vertex has exactly
one distance-three antipode. Each vertex is adjacent to
precisely one of each other antipodal pair: it cannot be
adjacent to both (then their distance is at most two), and
it has k neighbors and there are k other pairs.

Take a nonadjacent pair a,b in the local graph on A at u
(such a pair exists because λ<k−1). If they have Y local
common neighbors, then the common neighbors on the opposite
side N(v) correspond to the members of A\{a,b} adjacent
to neither, by the antipodal rule. Their number is
k−2−2λ+Y. Counting the root u, all common neighbors total
  μ=1+Y+(k−2−2λ+Y), hence Y=λ/2 since μ=k−λ−1.
But λ=2t−1 is odd. This contradiction eliminates the last row.

## Related ranges and limits

Combining (10.2) with the 2026 Chen et al. diameter bound also
verifies the curvature conjecture for amply regular graphs of
any diameter with μ≥λ+2. The pure diameter inequality used in
that inference does fail for the icosahedron and its Cartesian
powers; these are not curvature counterexamples because the
transverse mode supplies the better bound above. No claim is
made here about all amply regular graphs of diameter four or
higher in the remaining parameter regimes.

One conclusion without distance-two regularity: every edge-regular graph
of diameter three whose valency is divisible by three satisfies the
conjecture. In the above geodesic, X=N[a]∩N[u] and
Y'=N[b]∩N[v] are disjoint, both of size λ+2, and lie in
N[a]∪N[b], which has size 2k−λ. Thus 3λ+4≤2k. For k=3t
this gives λ≤2t−2, precisely what (10.2) needs. This observation
does not require a constant distance-two common-neighbor count.
