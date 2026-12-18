# The positive-semidefinite Graph Complement Conjecture reduces to prime graphs

Research draft. We prove that complementary minimum-vector-rank excess cannot grow under arbitrary graph substitution. The exact positive-semidefinite Graph Complement Conjecture (GCC+) is therefore equivalent to its restriction to modularly prime graphs. This is a reduction, not a proof of the conjecture on the remaining prime graphs.

## 1. Definitions and theorem

All graphs are finite, simple, and nonempty. A faithful real vector representation of G consists of nonzero Euclidean vectors x_i indexed by V(G), with x_i·x_j=0 if and only if i,j are nonadjacent, for i≠j. Write r(G)=mvr(G) for the least ambient dimension. The vectors can be normalized to unit length without changing which dot products vanish. Every n-vertex graph has r(G)≤n, for instance from the positive definite Gram matrix I+εA_G for sufficiently small ε>0. Write Ḡ for the simple complement and put
\[
 D(G)=r(G)+r(\overline G)-|V(G)|-1.
\]

Given a graph Q, a vertex v of Q, and a graph H, the substitution X=Q[v←H] deletes v, inserts H, and joins each old outside vertex to all or none of H according as it was adjacent or not to v in Q. Complementing substitutes H̄ at v in Q̄.

**Theorem.** For every such substitution,
\[
 D(Q[v\leftarrow H])\ \le\ \max\{D(Q),D(H)\}.
 \tag{1}
\]
Consequently the excess under simultaneous or iterated substitution is at most the maximum input excess. Every graph has an induced prime subgraph with excess at least its own.

## 2. Substitution bound

Take a faithful representation of Q in R^a with a=r(Q) and denote its vectors by x_w. Put
\[
 U=\left(\operatorname{span}\{x_v,\ x_w:\ w\ne v,\ vw\notin E(Q)\}\right)^\perp,
 \qquad s=\dim U .
\]
All x_v and all vectors in U are perpendicular to every x_w with w a nonneighbor of v. A neighbor of v has a nonzero projection on the line R x_v.

Let b=r(H). Choose any u≤min{s,b−1} nonnegative integer and a u-dimensional subspace U' of U. Enlarge R^a by exactly b−1−u new Euclidean dimensions, disjoint orthogonally from R^a, and let W be the orthogonal sum of those new dimensions with R x_v and U'. Thus dim W=b. Put a faithful b-dimensional representation of H isometrically inside W and leave all outside vectors x_w unchanged.

Every original nonedge crossing to H stays orthogonal because x_w⊥W for every outside nonneighbor. For each outside neighbor, its projection into W is nonzero because its x_v component is nonzero. To make every corresponding cross-edge nonzero, rotate the entire representation of H by a single generic orthogonal transformation of W. For b≥2, under Haar-uniform rotation the image of any specified nonzero H-vector is uniform on its sphere, so the probability that its product with any specified nonzero projection vanishes is zero. There are only finitely many such pairs. When b=1, each such dot product is already nonzero for either orientation of the line. Orthogonal rotation preserves all internal dot products and every vector remains nonzero. We obtain
\[
 r(X)\le a+b-1-u.
 \tag{2}
\]
The same construction in the complement yields r(X̄)≤ā+b̄−1−ū for 0≤ū≤min{s̄,b̄−1}, using the same replaced vertex v. The two representations can be chosen independently.

Write m=|V(Q)|, n=|V(H)|, and d=deg_Q(v). The defining span for U uses 1+(m−1−d)=m−d vectors; on the complement side it uses 1+d. Therefore
\[
 s+\overline s\ge a+\overline a-m-1=D(Q).
 \tag{3}
\]
Because b,b̄≤n, each of b−1 and b̄−1 is at least D(H). Since |X|=m+n−1, (2) gives
\[
 D(X)\le D(Q)+D(H)-(u+\overline u).
 \tag{4}
\]
If either defect is nonpositive, use u=ū=0 and get (1). Otherwise set k=min{D(Q),D(H)}. Choose u=min{s,k} and ū=k−u. Then ū≤s̄ by (3), and u≤b−1, ū≤b̄−1 because both capacities are at least D(H)≥k. This is an admissible choice in (2); (4) is exactly (1).

## 3. Prime and positive-semidefinite consequences

A module M in G is a vertex set such that every vertex outside M is adjacent to all or none of M. Call G prime if it has no module with 2≤|M|≤|G|−1. If such a module exists, H=G[M] and Q=G[(V(G)∖M)∪{v}] for any representative v∈M are both strictly smaller induced subgraphs, and G=Q[v←H]. Apply (1) and induct. This proves the prime-subgraph assertion without any canonical decomposition theorem. Equivalently, the maximum D over all nonempty induced subgraphs of a graph equals the maximum D over its prime induced subgraphs. If desired one can additionally require the selected prime subgraph to be complement-critical in the sense of Li–Nathanson–Phillips: take a minimum-order induced P with D(P)≥D(G). A proper induced subgraph with both ranks unchanged would strictly increase D, which is impossible by choice of P.

Write mr_+(G) for the minimum rank of a real symmetric positive semidefinite matrix whose off-diagonal nonzeros are exactly the graph edges. A Gram representation for mr_+ may have zero vectors only at isolated vertices, so mr_+(G)=r(G) if there are none, and in general mr_+(G)≤r(G). A prime graph on ≥3 vertices has neither an isolated nor a universal vertex: otherwise the complement of that vertex would be a proper nontrivial module. Thus mr_+=r for both the prime graph and its complement, and on orders one and two the mvr rank sum is trivially at most the order plus two. It follows directly that **GCC+ on all prime graphs is equivalent to GCC+ on all graphs**: if the prime PSD sums satisfy the bound then D≤1 on primes, hence on all graphs, and the mvr bound implies the PSD bound.

For clarity, the global mvr and PSD conjectures are themselves equivalent, as already stated by Li–Nathanson–Phillips. An isolated vertex v in one graph contributes exactly one dimension to its nonzero mvr representation, by orthogonal direct sum. On the complementary side v is joined to every other vertex and contributes zero extra dimensions: adjoin a vector in the existing nonzero span avoiding all the finitely many orthogonal hyperplanes. For |G|≥2, removing such a v keeps D unchanged. If neither side has an isolated vertex, the two ranks equal mr_+ separately. This independently gives the known equivalence.

As a simple infinite example, P₄ and its complement have representations in dimension three: along the path use e₁, e₁+e₂, e₂+e₃, e₃, and its complement is isomorphic to P₄. Thus arbitrary recursive P₄ substitutions, with graph joins and disjoint unions likewise permitted, satisfy GCC+. More generally any substitution closure of classes already verified in the mvr bound inherits it. This is not a modular-prime reduction for the weaker ordinary signed minimum-rank hypothesis alone, and the Gram construction enforces no Strong Arnold property.

## 4. Prior boundaries

- The original Graph Complement Conjecture comes from the 2006 AIM minimum-rank workshop. The strengthened real PSD version is Conjecture 1.2 of [Barioli–Fallat–Gupta–Li, Discrete Mathematics 349 (2026), 114861](https://arxiv.org/pdf/2505.24577#page=3); their Theorem 2.3 proves a weak bound with a coefficient greater than one. Their Conjecture 1.3 imposes the Strong Arnold property and is distinct from our result. The δ-conjecture and its 2026 claimed solution are a different problem and not used.
- [Barioli–Barrett–Fallat–Hall–Hogben–Van der Holst, Linear Algebra and its Applications 436 (2012), 4373–4391](https://doi.org/10.1016/j.laa.2010.12.024) introduced the strengthened formulations and established join results. [Li–Nathanson–Phillips, Electronic Journal of Linear Algebra 27 (2014), pp. 100–123, Observation 2.4 and §3](https://emis.de/ft/34436#page=4) give the mvr join/disjoint-union formulas, the mvr/PSD equivalence, and prior reduction to complement-critical graphs. Complement-critical graphs need not be modularly prime (their Proposition 5.2 includes stars). The new ingredient here is control under every module substitution, via the two complementary capacities in (3).
- [Jansrang–Narayan, Operators and Matrices 15 (2021), 589–614, §§4–5](https://files.ele-math.com/articles/oam-15-40.pdf#page=21) treat specified shadow constructions and explicitly prove preservation for their Shad(G) when the base has no isolates. That Shad(G) is precisely substitution of an independent pair at every vertex; credit this special case. Their other S(G) does not in general consist of uniform modules.
- Sidney Holden's public September 2026 SP-10 package has substantial substitution antecedents in the [round 2 archive](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-further-2026-09-14/SP-10/submitted/prior/SP10_round2_results.zip) (REPORT.md §§4–5) and [round 3 archive](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-further-2026-09-14/SP-10/submitted/prior/SP10_round3_research.zip) (manuscript/report.tex, lines 177–270). Round 2 proves arbitrary-quotient rank bounds when every module has both representation ranks at least three, with a further path-module case allowing at most two unchanged singleton vertices. Round 3 uses layered proper colorings in new dimensions and generic orientations to prove GCC+ for an arbitrary quotient when all modules are nontrivial (order ≥2) and each satisfies the vector rank bound, conditional on Hall's Delta Theorem. It explicitly identifies the all-but-one singleton case as outside that guarantee. There is a tradeoff: the present theorem needs a bound on the quotient excess and permits arbitrarily many singleton modules, uses unused directions within the existing quotient spaces, and proves the quantitative maximum limit unconditionally. Holden's unrestricted-quotient, all-nontrivial result is not a consequence of (1); in some covered cases his prior bounds are numerically sharper. Generic orientations are already in this earlier work. The main [Holden SP-10 manuscript](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-further-2026-09-14/SP-10/manuscript.md) establishes a distinct partial result for bipartite graphs with degree at most four on one side.
- Focused searches on minimum vector rank, graph-complement prime reductions, substitution/modules, lexicographic products, vertex duplication, the deposited Holden archives, and the public Cinna Davis repository did not locate the existing-quotient spare-space argument or an exact arbitrary modularly-prime reduction. This is bounded priority evidence only.