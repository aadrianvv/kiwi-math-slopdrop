# Fixed end degree does not uniformly bound the number of two-ended Cayley minor types
Research note, 19 December 2026.

[Georgakopoulos–Hamann, *A Full Halin Grid Theorem*, §5, pp. 1070–1071](https://link.springer.com/content/pdf/10.1007/s00454-024-00707-0.pdf#page=11) (online 2024) expect finitely many minor-twin classes of two-ended Cayley graphs at each fixed end degree, and ask whether the number might even be uniformly bounded. The fixed-degree finiteness, indeed finiteness of actual isomorphism types for locally finite vertex-transitive graphs at each degree, follows from [DeVos–Mohar, Theorem 3.1](https://arxiv.org/pdf/1110.4885#page=10). There is **no uniform bound**: at end degree \(p\) for each odd prime \(p\ge5\), there is an antichain of at least
\[
  \frac1h\binom h{\lfloor h/2\rfloor}\ \ge\ \frac{2^h}{h(h+1)},\qquad h=(p-1)/2,
\]
even among Cayley graphs of the one group \(C_p\times\mathbb Z\). This differs from the original authors' chains of cylinders with varying end degrees. The full Conjecture 5.1 for countable Cayley graphs is not asserted here.

## 1. Equal-width rigidity for Cartesian strips

Write \(R\) for the double ray with vertices \(\mathbb Z\) and edges at distance one. For **any** finite connected \(F,H\) with the same order \(d\), the Cartesian product strips satisfy
\[
                  F\square R\preceq_{\rm minor}H\square R
       \quad\Longleftrightarrow\quad
                  F\text{ is isomorphic to a spanning subgraph of }H .
\tag{1}
\]
The reverse implication is immediate. Each strip has two ends of degree \(d\): the \(d\) vertical rails give the lower bound, and any \(d+1\) rays of one end would all cross a sufficiently distant single \(d\)-vertex slice. These are precisely the two ends because \(F,H\) are connected, their slices are finite and connected, and edges move the layer index by at most one.

For the forward implication take a minor model. For every source vertex pick a witnessing edge for each incident source edge and keep a finite subtree of its branch set connecting the finitely many chosen endpoints. Thus we may assume finite branch sets. For each source vertical rail, concatenate the paths within its successive branch sets between the chosen vertical connectors. This is a double ray, and the \(d\) double rays so obtained are disjoint.

The positive source tails all go to one target end, and the negative source tails all go to one target end. Indeed any finite target cut meets only finitely many of the disjoint branch sets. Beyond their source layer indices, each source tail subgraph (all rails and all induced tail slices) is connected. Its witnessing subgraph avoids the cut and joins the lifted tails. For the target slice at height zero this places the tails of each sign on a single side. The two signs cannot go to the same end: the two disjoint tails from each of the \(d\) lifted double rays would then contradict end degree \(d\).

Each lifted double ray therefore meets every target slice. Since there are precisely \(d\) vertices in each slice, each ray uses exactly one vertex there and their union uses every target vertex. A lifted ray cannot move horizontally within a slice since it would need two vertices there; hence it is an actual vertical rail. No source branch set can use any vertex of another assigned rail: the vertex is already on the lifted ray that uses only the other rail's source branch sets and their chosen connectors. Thus the source rails biject with target rails and all branch-set vertices for a source rail are confined to its assigned target rail. A source edge between different rails can be witnessed only by a target edge between those assigned rails, which requires adjacency in \(H\). This proves (1).

In particular, two such strips of the same width are minor-twins exactly when their finite bases are isomorphic. By contrast, the whole class of Cartesian strips, without fixing their width, **is** well-quasi-ordered by minors: any finite minor model \(F\preceq H\) produces \(F\square R\preceq H\square R\) by using the same model independently in each slice, with vertical witnesses at the same chosen base vertices. Apply the finite Graph Minor Theorem. This does not classify general two-ended Cayley graphs.

## 2. Many minor types at one degree

The connected circulants \(C_d^j\) for \(1\le j\le\lfloor d/2\rfloor\), formed by making cyclic distances at most \(j\) adjacent, give a strict minor chain of that length after taking products with \(R\). All products are Cayley graphs of \(C_d\times\mathbb Z\), all of end degree \(d\); strictness follows from increasing base edge counts in (1).

For the larger antichain, let \(p\ge5\) be prime and take all symmetric subsets of nonzero differences in \(C_p\) formed by choosing exactly \(\lfloor h/2\rfloor\) of the \(h=(p-1)/2\) inverse pairs. These finite Cayley graphs are all connected and all of the same degree. Two isomorphic graphs among these differ by a multiplier of \(C_p\): an isomorphism conjugates the source translation group onto a subgroup of order \(p\) in the target automorphism group. Both this subgroup and the target translations are Sylow \(p\)-subgroups, since \(p!\) contains only one factor \(p\). Composing with an automorphism of the target yields an isomorphism normalizing the translations; its action on vertices is affine and so it carries the difference set by a multiplier. Since negation acts trivially on symmetric subsets, each isomorphism class has at most \(h\) such subsets. The lower bound follows. Distinct base isomorphism classes have the same number of edges, so a spanning-subgraph embedding would make them isomorphic; (1) gives the claimed strip antichain.

## 3. The prior fixed-degree upper argument

DeVos–Mohar's two-ended ring theorem gives an automorphism-invariant partition into blocks of a common size \(s\), ordered as \((X_i)_{i\in\mathbb Z}\), with edges spanning at most \(t\) blocks in that order and \(st=\kappa_\infty\), the minimum size of a vertex set separating the two ends. Their 2011 preprint has this as Theorem 3.1. In this setting the end degree equals \(\kappa_\infty\). For the upper bound, \(t\) consecutive blocks give such cuts arbitrarily far into each end. For the lower bound take a minimum cut \(S\) between the ends, and the finite vertex boundary \(T_n\) of the component of \(G-B_n(S)\) containing a fixed end, where \(B_n(S)\) is the distance-\(n\) neighborhood of \(S\). Any set of fewer than \(|S|\) vertices separating \(S\) from \(T_n\) would separate the two ends: any connection between the end tails must pass through \(S\) and then into that component through \(T_n\). Menger gives \(|S|\) disjoint paths from \(S\) to \(T_n\). The paths use all start vertices of \(S\), so after departure they lie on the chosen side of \(G-S\) for large \(n\). Local finiteness and a diagonal subsequence yield \(|S|\) disjoint rays there.

For fixed end degree \(d=st\), the possible \(s,t\) are bounded. The automorphism action on the ordered blocks is a transitive subgroup of the symmetries of the double ray, whose translation subgroup has at most two orbits on the blocks. Thus some automorphism shifts by a period \(q\in\{1,2\}\) blocks. Label one period arbitrarily, and label all others by transporting under this shift. The entire graph is specified by the adjacency table for this finite period and the finitely many nearby periods within block reach \(t\). Hence there are only finitely many isomorphism types at fixed end degree. We use this as a short consequence of their theorem, not as the new part of the result.
