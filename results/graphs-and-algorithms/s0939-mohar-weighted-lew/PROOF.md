# A unique minimum-Euler-genus embedding without LEW weights

**Theorem.** There is a simple 3-connected 15-vertex graph with a unique minimum-Euler-genus embedding, on the torus, of face-width three, for which no positive edge weighting makes every facial cycle shorter than every noncontractible cycle. This refutes the converse in [Mohar's August 1995 *LEW Embeddings of Weighted Graphs* conjecture](https://users.fmf.uni-lj.si/mohar/Problems/LEW.HTM). The known forward implication is untouched: see [Thomassen, *Embeddings of graphs with no short noncontractible cycles*](https://doi.org/10.1016/0095-8956(90)90115-G) and Mohar's weighted formulation at the preceding link. The separate algorithmic questions [Mohar–Thomassen 5.1.10](https://www.sfu.ca/~mohar/Book/BookProblems.html#:~:text=Problem%205.1.10) are not claimed here.

## 1. The graph and its embedding

Take the unit square grid modulo the lattice
\[
 L=\{(x,y)\in\mathbb Z^2:x+3y\equiv0\pmod {10}\}.
\]
Writing a vertex as its residue \(z=x+3y\), the resulting graph \(H\) has vertices \(\mathbb Z_{10}\) and neighbors \(z\pm1,z\pm3\). In particular \(H\) is the bipartite crown graph \(K_{5,5}\) minus a perfect matching. Its natural torus quadrangulation has the ten faces
\[
 F_z=(z,z+1,z+4,z+3)\qquad (z\in\mathbb Z_{10}),
\]
with unit-square lower-left corner of residue \(z\). Call them white for even \(z\), black for odd \(z\). Each edge is on one face of each color, because the origins on its two sides differ by 1 or by 3. The lattice has no nonzero point in the integer box \([-2,2]^2\): there \(|x+3y|\le8\), and \(x=-3y\) only gives zero in the box. Thus the projection of each closed unit square is embedded.

Form \(G\) by adding one vertex of degree four to each of the five white faces, adjacent to all four of its boundary vertices, with the star drawn inside that face. This gives the stated torus embedding \(\Pi\). Graph \(H\) is 3-connected: after deleting at most two vertices, at least three vertices remain on each side of its bipartition; any two on one side share a neighbor on the other since each misses at most one, and there is a surviving edge between the sides. Each newly added vertex with four distinct neighbors preserves 3-connectivity.

Any essential simple closed curve in the torus meeting \(H\) in \(j\le2\) points gives a contradiction. If \(j=0\) it stays in one disk face. If \(1\le j\le2\), cut it at those \(j\) points and lift its arcs consecutively. Each arc lies in the closure of one lifted unit square and has displacement of \(\ell_\infty\)-norm at most 1. The entire displacement is a nonzero lattice vector of norm at most \(j\), impossible. Adding the stars cannot decrease face-width. Face-width actually equals three: connect in order the lifted vertices \((0,0),(1,0),(2,0),(3,-1)\) by arcs interior to the black squares of lower-left corners \((0,-1),(1,0),(2,-1)\), respectively, except at their endpoints. These three squares and the first three vertices are distinct modulo \(L\); the last vertex equals the first modulo \(L\). The resulting simple essential curve meets exactly those three graph vertices in \(\Pi\).

## 2. Uniqueness in Euler genus at most two

In a cellular embedding of the simple bipartite 4-regular graph \(H\), every face has length at least four. In fact a face walk cannot immediately reverse along the same edge at any degree-four vertex, and has even length. Thus \(f\le 2e/4=10\), so \(v-e+f\le 10-20+10=0\). Every embedding in a closed connected surface yields a cellular one by taking a regular neighborhood of \(H\) and capping its boundary circles, without increasing Euler genus. If the original surface has Euler genus at most two, capping must preserve its Euler characteristic, so the original embedding of \(H\) is cellular. Indeed a complementary connected surface with \(b\ge1\) boundary circles has Euler characteristic at most \(b\), with equality only for a disk, and this compares the complementary pieces directly to the caps. The Euler bound forces exactly ten faces, all length four. Each such face has four distinct vertices, since a repetition in a four-step walk in this simple bipartite graph would entail an immediate reversal.

Now take any embedding of \(G\) in Euler genus at most two and restrict to \(H\). Each added star has its interior in one disk face of that restriction, which must contain its four neighbors on its boundary. Four vertices with two on each side of a bipartition have at most one 4-cycle on them. Hence all five designated white faces of \(H\) must be faces in the restriction.

Here the white faces uniquely force the black ones. For a transparent check, write
\[
 A_i=2i,\qquad B_i=2i+5\pmod{10}\qquad (i\in\mathbb Z_5).
\]
Exactly the pair \(A_iB_i\) is missing for each \(i\), and the white face \(F_{2j}\) has \(A\)-pair \(\{j,j+2\}\) and \(B\)-pair \(\{j+3,j+4\}\) in these indices. At a degree-four vertex an unordered pair of incident edges can be used as a facial corner at most once: it must occupy one sector of the cyclic order. Consequently no additional face may contain a corner of any of the prescribed white faces.

By cyclic shifts there are two possible \(A\)-pairs to check in a candidate additional 4-face. For \(A\)-pair \(\{0,1\}\), the allowable \(B\)-indices initially are \(\{2,3,4\}\). The pair \(\{3,4\}\) is forbidden by the white corner at \(A_0\) from \(F_0\), and \(\{2,3\}\) is forbidden by the white corner at \(A_1\) from \(F_8\). Thus only \(\{2,4\}\) remains, and this is exactly the black face \(F_9\). For \(A\)-pair \(\{0,2\}\) the available \(B\)-indices are \(\{1,3,4\}\). Any two use a \(B_3\) or \(B_4\) corner from \(F_0\), so there are no candidates. Shifting shows that the only five admissible additional 4-faces are precisely the five black faces of \(\Pi\). No cycle can bound two faces of the same embedding here, since again it would use the same unordered corner twice. Therefore the full facial list is forced.

A cellular embedding with that facial list is unique up to a homeomorphism preserving the labeled graph: the surface is obtained by attaching disks along those cycles, and the graph identification extends over the corresponding disks. In particular the surface is the torus, not the Klein bottle. Finally the single star inserted in each white disk is unique up to homeomorphism fixing the boundary, by the same disk-extension argument on the four resulting triangular regions. This proves that \(G\) has precisely one embedding of Euler genus at most two and none of smaller Euler genus.

## 3. The weight obstruction

Let \(W\) be the sum of the weights of the twenty edges of \(H\), with no restriction needed on the other edges. The five unchanged black facial squares partition those edges, so their average weight is \(W/5\).

Translations in \(\mathbb Z_{10}\) and multiplication by 3 induce torus homeomorphisms preserving the grid embedding of \(H\), and act transitively on its edges. In coordinates multiplication by 3 is the quarter-turn \((x,y)\mapsto(-y,x)\), since \(3^2\equiv-1\pmod {10}\). Apply that group to the 4-cycle \((0,1,2,3)\) (closing by the edge from 3 to 0 of displacement \(-3\)). Its lifts have displacement \((3,-1)\), a nonzero lattice vector, so all cycles in the orbit are essential in the same torus, also after the stars are added. It is not necessary that the translating homeomorphism preserve the set of added stars. Averaging the twenty-edge incidence vector over the group gives constant \(4/20\), because the cycle has four edges and the action on edges is transitive. Hence these noncontractible cycles likewise have average weight \(W/5\). The requirement that all five black facial squares be strictly lighter than every cycle in this orbit contradicts equality of the averages.

## 4. Priority and scope

The primary conjecture above stipulates 3-connectivity and face-width at least three, and expressly compares Euler genus across all other embeddings, not just orientable genus. Known [Robertson–Zha–Zhao, *On the flexibility of toroidal embeddings*](https://doi.org/10.1016/j.jctb.2007.03.006) concerns uniqueness among torus embeddings of representativity at least four, with exceptional classes derived from the four-by-four grid; it neither gives the full Euler-genus uniqueness here nor decides weighted LEW. The counterexample above is in representativity three and is independently certified. Targeted searches for the exact weighted conjecture, name, and crown-graph connection did not locate a prior counterexample.