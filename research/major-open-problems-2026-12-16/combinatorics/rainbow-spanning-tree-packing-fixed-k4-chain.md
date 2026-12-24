# Two rainbow spanning trees are NP-complete on a fixed planar bandwidth-three host family

**Theorem.** For \(k\geq 1\), let \(G_k\) consist of a chain of \(k\) disjoint labelled copies of \(K_4\), joining consecutive copies by the edges \(3_i1_{i+1},4_i2_{i+1}\). Given a proper edge coloring of \(G_k\) whose color classes all have size two, deciding whether its edges partition into two rainbow spanning trees is NP-complete. Counting the partitions, ordered or unordered, is \(\#\mathrm P\)-complete under polynomial-time counting reductions. The uncolored graph is determined by \(k\) alone. It is simple, planar, 2-vertex-connected, of maximum degree at most four, and has bandwidth and pathwidth three. The graph always packs two spanning trees when colors are ignored.

**Prior and scope.** Bérczi, Csáji and Király, [*On the complexity of packing rainbow spanning trees*, Discrete Math. 346 (2023), 113297](https://doi.org/10.1016/j.disc.2022.113297), [author version, §3, Theorem 1 and its proof](https://arxiv.org/pdf/2206.11924#page=5), established NP-completeness for two trees with every color used twice and the uncolored graph already a two-tree union. Their construction uses a common root joined by parallel pairs and has adjacent equally colored edges at the variable–clause connections. It supplies the variable propagation idea used below. The strengthened restrictions here come from replacing its variable–clause graph wiring by purely color-based wiring, using paired \(K_4\) clauses. This does not assert hardness for a stronger notion requiring every color pair to be local in the bandwidth order, and is not a claim about a general rainbow tree packing conjecture. Targeted searches for prior simple/proper, planar and bounded-width hardness, and an exact two-tree counting result, did not reveal this restricted theorem.

## 1. The fixed host and its forced local decomposition

The lexicographic vertex order \((1_1,2_1,3_1,4_1,1_2,\ldots,4_k)\) has edge spans at most three. For a path decomposition, alternate the four vertices of block \(i\) with the four connector endpoints \(\{3_i,4_i,1_{i+1},2_{i+1}\}\). The \(K_4\) forces width at least three in either sense (four pairwise adjacent vertices require span at least three, and pairwise intersecting bag intervals have a common bag). Each block vertex meets at most one connector. Deleting any vertex leaves all blocks connected and at least one link at each interblock cut, so \(G_k\) is 2-vertex-connected. For planarity, when attaching a block use a face incident to the edge \(3_i4_i\) of the last block. Place the new \(K_4\) there with \(1_{i+1}2_{i+1}\) on its outside face and draw the two connectors disjointly in a narrow strip. This can be repeated in a face incident to the next \(3_{i+1}4_{i+1}\).

There are \(4k\) vertices and \(6k+2(k-1)=2(4k-1)\) edges. Thus two edge-disjoint spanning trees automatically partition all edges. Each tree's restriction to a \(K_4\) has at most three edges by acyclicity, hence both restrictions have exactly three and are spanning trees of that block. A three-edge star has a triangular complement, so the two trees restrict to complementary three-edge paths. Each tree must cross each cut between consecutive blocks and gets exactly one of its two connectors. Conversely, any choices of complementary paths in all blocks and opposite connectors at every cut give two global spanning trees: their blocks are internally connected and the contracted chain is connected. In particular, this converse proves the uncolored packing assertion independently of the input coloring. For comparison, a simple graph of bandwidth at most two on \(n\geq 2\) vertices can have only \(2n-3\) edges, too few for two spanning trees.

In the reduction, a bit on an edge is 1 for membership in the first tree. Since a color has exactly two edges and both trees are rainbow, every color pair has opposite bits. We color each connector pair with its own color; this is proper since the two connectors have disjoint endpoints. By the decomposition above these color constraints are automatically met and create no coupling between blocks.

## 2. The two local tables and the coloring reduction

The source is monotone not-all-equal 3-SAT with three distinct variables per clause and at least two occurrences of every variable. This is NP-complete even when each variable has exactly four occurrences, the source in Bérczi–Csáji–Király §3. Use one \(K_4\) block per variable occurrence and two more blocks per clause, with any fixed order along the chain. The description below pairs edges into distinct colors; every edge occurs in exactly one pair.

**Occurrence block.** With block vertices \(u,v,w,z\), give \(uz,vw\) one internal color. The other edges \((uv,uw,vz,wz)\) in that order form the sides of the cycle \(u,v,z,w,u\) (listed by names, not by cycle order). The exhaustive first-tree choices consistent with the internal color are
\[
\begin{array}{c|c|c}
x & \text{cycle-edge bits} & \text{first-tree edge set}\\ \hline
0 & (0,1,1,0) & \{uw,vz,uz\}\ \text{or}\ \{uw,vz,vw\}\\
1 & (1,0,0,1) & \{uv,wz,uz\}\ \text{or}\ \{uv,wz,vw\}.
\end{array}
\]
Indeed, a first tree has one diagonal, and two cycle sides. If the sides are adjacent, one diagonal closes a triangle and the other forms a star, neither yielding complementary paths. If the sides are opposite, either diagonal makes a path and its complement is also a path.

Use cyclic indices \(p=1,\ldots,d\) for the occurrences of a given variable. Pair \(uv\) in occurrence \(p\) with \(vz\) in occurrence \(p+1\) (cyclically). The two bits are \(x_p,1-x_{p+1}\), so the opposite-bit condition gives \(x_p=x_{p+1}\). The pairs span distinct blocks because \(d\geq 2\). In each occurrence block, the two remaining ports are \(wz\), with bit \(x_p\), and \(uw\), with bit \(1-x_p\).

**Paired clause blocks.** In either of the two clause blocks label one vertex \(o\) and the others \(a,b,c\). Its three spokes \(oa,ob,oc\) correspond to the ordered clause variables, with the other three edges called rims. The following first-tree rim choices, up to a simultaneous permutation of \(a,b,c\), are exhaustive:
\[
\begin{array}{c|c}
\text{first-tree spokes} & \text{first-tree rims}\\ \hline
\varnothing\ \text{or}\ \{oa,ob,oc\} & \text{none permitted}\\
\{oa\} & \{ab,bc\}\ \text{or}\ \{ac,bc\}\\
\{oa,ob\} & \{ac\}\ \text{or}\ \{bc\}.
\end{array}
\]
The uniform patterns make a star in one tree. For a two-spoke pattern, the single rim \(ab\) would close a triangle and leave \(c\) unattached; the other two choices give complementary paths. Complementing gives the singleton-spoke row.

Pair each original clause spoke with \(wz\) in its occurrence block, and each copy spoke with \(uw\) in the same occurrence block. Thus the first clause's three spoke bits are the complements of the variable bits, and the copy's are the variable bits. Finally pair each original rim with its same-labelled copy rim. These pairs work exactly when the copy selects the complementary path of the original clause. All variable–clause and rim-copy pairs have edges in different disjoint blocks. The internal \(uz,vw\) pair is also disjoint, so the whole edge coloring is proper.

**Equivalence.** An ordered rainbow partition determines the common bit of each variable. The first clause block must have nonconstant spoke bits for every clause, hence the assignment satisfies not-all-equal. Conversely, for any satisfying assignment take either of the two occurrence choices at each block, and either admissible rim choice in each original clause block. The copy is its complement. Take either opposite connector assignment at every cut. The host decomposition proves spanning, and every color pair has opposite bits. All operations are polynomial. An ordered pair of proposed trees is checked in polynomial time, proving NP membership. Counts of occurrences may vary; two is the only lower bound needed.

## 3. Exact counting

If the formula has \(v\) occurrences and \(m\) clauses, the constructed chain has \(k=v+2m\) blocks. For each satisfying assignment, the preceding choices are independent and exhaustive: two diagonal orientations at each occurrence; two rim choices at each original clause with the copy forced; and two choices at each interblock cut. Therefore
\[
\#\{\text{ordered rainbow tree partitions of }G_k\}
=2^{v+m+k-1}\#\{\text{satisfying assignments}\}.
\]
The unordered count is half the ordered count: a partition into two nonempty disjoint edge sets has two orderings. Both counts belong to \(\#\mathrm P\): guess the first edge set, and for the unordered count require that a fixed edge be in that first set.

For completeness the counting source can also be put in the required syntactic form. The ternary monotone NAE relation has six tuples and hence is nonaffine over \(\mathbb F_2\). The dichotomy of [Creignou and Hermann, *Complexity of generalized satisfiability counting problems* (1996)](https://doi.org/10.1006/inco.1996.0016) makes its constraint counting \(\#\mathrm P\)-complete. If the source permits repeated variables in a triple, an all-equal-variable triple is immediately unsatisfiable. For a triple \(x,x,y\) with distinct variables \(x,y\), use a fresh Fano plane with its missing-line variables \(y,a,b\), identifying only \(y\) with an original variable. Impose its other six line constraints and additionally \(\mathrm{NAE}(x,a,b)\). Every resulting clause uses distinct variables. The full Fano plane cannot be NAE-colored: seven mixed lines would account for seven same-color pairs, whereas there are at least nine such pairs on seven vertices, every pair on exactly one line. Thus the six present lines force \(y,a,b\) all equal. Each pair of the four off-line points lies on a unique present line with one of \(y,a,b\), so at most one off-line point can have the missing line's color. Conversely every such off-line choice satisfies all six constraints. There are exactly five extensions when \(x\ne y\), and none otherwise. These fresh gadgets give a readily known factor \(5\) per repeated-variable clause. Duplicating the entire resulting clause list then ensures at least two occurrences of every used variable and leaves the number of assignments unchanged. Isolated input variables, if any are declared, contribute a known factor of two apiece. The cases of an empty formula or a visibly impossible repeated-variable clause can be counted directly. The displayed formula now proves \(\#\mathrm P\)-hardness on the stated host and color class under a polynomial-time reduction with explicit integer rescaling, not a parsimonious reduction.

The dependency-free [local-table verifier](rainbow-k4-local-tables-check.js) exhausts the two K4 tables and the six-line Fano gadget. It is not needed for the proof.
