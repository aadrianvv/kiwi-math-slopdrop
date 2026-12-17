# Tuza's factor two for every complete multipartite graph

Research manuscript, 17 December 2026. Independently proof-checked here. Scope: arbitrary finite part count and arbitrary part sizes. Not a result for all 5-colourable graphs, split graphs, or cographs. External priority not certified.

## 1. Statement

For a finite simple graph G, let ν(G) be the largest size of an edge-disjoint triangle family and τ(G) the smallest size of a set of edges meeting every triangle. If G is complete multipartite, then τ(G) ≤ 2ν(G). More strongly, one can take the triangle transversal to be the edges inside the halves of a particular vertex bipartition that does not split any part. The proof uses only Vizing's edge-colouring theorem, and produces the packing and that bipartition explicitly.

By [Olariu’s characterization](https://www.sciencedirect.com/science/article/pii/0020019088901433), this also gives Tuza’s inequality for every paw-free graph: each connected component is triangle-free or complete multipartite, and both counts are additive over components. A paw is a triangle with one pendant edge. This corollary adds no further packing argument.

## 2. Balanced whole-part cut and the two candidate packings

Graphs with at most two nonempty parts contain no triangle, so suppose there are at least three. Split the whole parts into two groups with vertex unions A, B of sizes a ≥ b. Choose first to minimize d=a−b. Among such splits maximize e_A=|E(G[A])| on the larger side (if a=b the tie is immaterial). Both sides are nonempty: any nonempty proper group of parts gives smaller imbalance than putting all vertices on one side. Write e_B=|E(G[B])|.

The e_A+e_B internal edges cover all triangles, since the crossing graph is bipartite. For either side, a proper edge colouring of an internal subgraph by at most the number of opposite vertices gives one edge-disjoint triangle per coloured edge: assign one distinct opposite vertex to each used colour, and extend each edge by that vertex. Its two required crossing edges exist because the cut does not split any part. No crossing edge repeats: edges with the same colour are a matching, and different colours use different opposite vertices. The internal edges are themselves all distinct. We will take the larger of two separately constructed packings; we never assert they can be united.

Vizing gives χ′(G[B])≤b≤a whenever the edge set is nonempty (and χ′=0 otherwise), so one packing has e_B triangles. If d=0, Vizing gives χ′(G[A])≤a=b, so the other has e_A triangles. If d>0, every part of A has size at least d: moving a part of size j with 0<j<d to B would change d to |d−2j|<d. Consequently Δ(G[A])≤a−d=b. If it is strictly less than b, Vizing again gives the full e_A packing.

## 3. The only possible colour overflow

Suppose d>0 and Δ(G[A])=b. In a complete multipartite graph the maximum degree is a minus the minimum part size, so there is a size-d part P in A. Move P to B. The two side sizes interchange: a−d=b and b+d=a. The new larger side is B∪P and has e_B+bd internal edges. The edge-count tiebreak therefore gives

    e_A−e_B ≥ bd ≥ a−1,

where bd−(a−1)=bd−b−d+1=(b−1)(d−1)≥0 because b,d≥1.

Use a Vizing edge colouring of G[A] with a palette of b+1 colours (some may be unused). A smallest colour class has size l≤floor((a−1)/2). For odd a this follows since all colour classes are matchings. For even a it follows by averaging: e_A≤ab/2 from Δ(G[A])=b, so e_A/(b+1)<a/2, and l is integral. Erase that smallest colour class and extend the rest into B. In this case the resulting packing has

    e_A−l ≥ e_A−(e_A−e_B)/2 = (e_A+e_B)/2

triangles. In the non-overflow cases, the larger of the two packing sizes e_A,e_B is also at least (e_A+e_B)/2. This proves the theorem, including integer rounding, since the exhibited packing has integral size.

## 4. Constructive and priority checks

The chosen whole-part split can be computed without enumerating all subsets: ordinary subset-sum dynamic programming on part sizes records an attainable a and, for each a, minimizes the sum of squared sizes of parts assigned to A. This maximizes e_A=(a²−sum_{i∈A}|P_i|²)/2 for that a. Among a≥|V(G)|/2 take the smallest a, then the stored maximizer. Standard constructive Vizing edge colouring then supplies the actual packing. Algorithmic novelty is not claimed.

The conjecture goes back to Tuza's 1981 problem (see the original references in the following papers); Nguyen Minh Vuong, arXiv:2612.12882v1 (8 December 2026), obtains the unrestricted 8/3 bound, not factor two. Aparna Lakshmanan, Bujtás and Tuza, *Small edge sets meeting all triangles of a graph*, Graphs and Combinatorics 28 (2012), DOI 10.1007/s00373-011-1048-8, settles all 4-colourable graphs via triangle-three-colourability. The contemporary complete-four-partite result of Chen and Hu, arXiv:2612.26692v1 (13 December 2026), improves the factor to the sharp 6/5 on that subclass for order at least 6. The result here keeps the conjectural factor two but removes any cap on the number of parts, so it does not improve the four-partite numerical result. Chahua and Gutiérrez, *On Tuza's conjecture in dense graphs*, Discrete Applied Mathematics 377 (2025), DOI 10.1016/j.dam.2025.06.049, gives earlier complete-four-partite factor 3/2 and split graphs with a minimum-degree hypothesis. Bonamy et al., arXiv:2105.09871v3 / DOI 10.46298/dmtcs.7660, treats threshold graphs and a balanced-even co-chain case; the introduction explicitly proposes all cographs as a natural larger target, not a proved scope. Targeted searches for arbitrary complete multipartite graphs under Tuza's packing-cover inequality did not locate the exact general statement. Do not equate complete multipartite graphs with arbitrary multipartite graphs (e.g. all 5-colourable graphs).

Method boundary: the proof uses the full set of crossing edges twice, in the numerical effect bd of moving one complete independent part, and in the matching-colour to opposite-vertex extension. Neither follows for arbitrary subgraphs of complete multipartite graphs.

### Optional exact-cover observation, not needed for the factor two

The stated whole-part cut actually yields a minimum triangle transversal. Here is the standard weighted symmetrization argument. In a largest triangle-free spanning subgraph F of G, successively clone the largest-degree representative of each original independent part to every vertex in that part. This never introduces a triangle (the representative has independent neighbours), cannot decrease edge count, and preserves each prior part's cloned property since its adjacency to a representative is uniform. Thus F can be taken as a blowup of a triangle-free graph on part indices with positive vertex weights equal to the part sizes; an edge ij has weight w_i w_j. Among these optimum index graphs choose one maximizing the sum of squares of the total vertex weights of its open-neighbourhood twin classes. If two distinct classes are nonadjacent, their common-neighbourhood weighted degrees must agree: otherwise cloning the smaller-degree class to the larger increases total edge weight. With equal degrees, cloning merges the two classes, keeps triangle-freeness and total edge weight, and does not split any other twin class. It strictly increases the squared-weight tie objective. Hence the optimum index graph is complete multipartite, and its triangle-freeness makes it complete bipartite (or edgeless). The maximum bipartite edge count is the largest ab over whole-part bipartitions, attained at minimal imbalance. This is only an optional confirmation of the cover; the proof above did not require a separate exact optimization claim.

The all-part scope is not just the earlier density regime. For example, take parts of sizes 2m, 2m, m, m, m and additionally m singleton parts. There are 8m vertices and (53m²−m)/2 edges, below Tuza's general dense threshold 7(8m)²/16 as recalled by Chen–Hu above. The chromatic number m+5 is unbounded, and the graph is not chordal or split because it contains an induced K₂,₂. This family is only an illustration of scope, not a second result.
