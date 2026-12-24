# The Cheeger constant can fall under coarsening even in a Cayley graph

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

Benjamini, [*Coarse Geometry and Randomness* (2013), Open Problem 1.69, author PDF p. 15](https://www.wisdom.weizmann.ac.il/~itai/stflouraug24.pdf#page=15), asks whether \(h(G_k)\ge h(G)\) for every vertex-transitive graph and every nontrivial maximal \(k\)-net graph. This fails already at \(k=2\). In fact the input Cayley graphs can have vertex Cheeger constant exactly 1 while their specified maximal 2-net graphs have Cheeger constants tending to zero. Their degrees are not uniformly bounded, so this does not answer the weakened vertex-transitive comparison with a multiplier depending on maximum degree. The separate questions in Open Problem 1.72 are treated in companion notes. A focused search for the problem number, Cayley graph nets and these crown-graph factors did not locate an exact answer.

For \(d\ge3\) let \(T_d\) be the infinite \(d\)-regular tree. For \(m\ge3\), let \(C_m\) have left vertices \(L_1,\ldots,L_m\) and right vertices \(R_1,\ldots,R_m\), with \(L_i\) joined to \(R_j\) exactly when \(i\ne j\). This is the crown graph. The pair \(\{L_i,R_i\}\) is independent and dominates the whole graph at radius one. The graph \(G=T_d\square C_m\) is the Cartesian product: an edge changes just one coordinate through one edge in that factor. It is Cayley, since \(T_d\) is Cayley for the free product of \(d\) two-element groups and \(C_m\) is Cayley for \((\mathbb Z/m\mathbb Z)\times(\mathbb Z/2\mathbb Z)\) with generators \((j,1)\) for \(j\ne0\); take the union of the lifted factor generators. Its graph distance is the sum of the factor distances.

Its outer-vertex Cheeger constant \(h(G)=d-2\). For the lower bound, orient \(T_d\) to a fixed end. The \(d-1\) children of every vertex are disjoint from the children of any other vertex, yielding at least \((d-2)|A|\) outside children for any finite vertex set \(A\) in the tree. Apply this slice by slice to the finite sets in \(G\) at each fixed crown coordinate; the resulting outside children in distinct slices are distinct outside neighbors in the product. For the upper bound, take large tree balls times the entire crown: their boundary-to-volume ratio is just that of a tree ball, tending to \(d-2\).

Root the tree at \(o\), and select the following product vertices:
- In the fiber over \(o\), select \(S=\{(o,L_j):2\le j\le m\}\).
- Over each vertex of odd depth select the pair with crown labels \(L_1,R_1\).
- Over each vertex of positive even depth select the pair with crown labels \(L_2,R_2\).

Call their union \(N\). Each chosen subset within a fiber is independent. Adjacent fibers have disjoint chosen label sets, so \(N\) is independent in the Cartesian graph and is 2-separated. Each nonroot fiber is already dominated by its selected pair. In the root fiber every right vertex has an adjacent selected left vertex because \(|S|\ge2\), and the only unselected left vertex \((o,L_1)\) is adjacent to a chosen \((v,L_1)\) over an odd neighbor of \(o\). Thus \(N\) is radius-one dominating and is an inclusion-maximal 2-separated set.

Join any two distinct points of \(N\) at \(G\)-distance at most four, as required by Benjamini's definition of \(G_2\). Then \(\partial_{G_2}S\) contains only vertices over tree depths 1 through 4, at most two per fiber. More precisely, the distances from the four possible labels to the root label set \(\{L_2,\ldots,L_m\}\) within the crown are respectively \(2,1,0,1\) for \(L_1,R_1,L_2,R_2\). For \(L_1\) the length-two path uses a right label distinct from both left labels, possible for \(m\ge3\). Hence there are two outside neighbors per fiber at depths 1 and 2, and one per fiber at depths 3 and 4. Writing \(b=d-1\), we obtain
\[
 h(G_2)\le \frac{|\partial_{G_2}S|}{|S|}
 =\frac{d(2+2b+b^2+b^3)}{m-1}.
\]
For example \(d=3,m=56\) gives \(h(G)=1\) and \(h(G_2)\le54/55<1\). Keeping \(d\) fixed and increasing \(m\) gives the stated vanishing comparison.
