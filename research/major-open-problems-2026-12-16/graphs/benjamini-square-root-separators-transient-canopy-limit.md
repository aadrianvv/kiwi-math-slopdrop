# Hereditary square-root separators do not force recurrent local limits

[Benjamini, “Euclidean vs. Graph Metric,” Question 2.2 (2012), PDF p. 3](https://www.wisdom.weizmann.ac.il/~itai/erd100.pdf#page=3) asks whether the uniformly rooted local limit of bounded-degree finite graphs with the square-root separation property is recurrent. The preceding page defines the property literally: for each subset \(S\) of vertices, at most \(\sqrt{|S|}\) vertices may be removed to leave components of size at most \(|S|/2\). **The answer is no, including this exact constant one.** There is a deterministic sequence of finite connected simple bipartite graphs of maximum degree five with that property, whose limit is almost surely transient. Its underlying infinite graph is also Liouville.

Take the product of the binary tree of height \(m\) with a path of \(2m+1\) vertices, and replace every edge by a path of length \(L=512\). Root uniformly in the resulting finite graph.

## 1. Weighted separators in a tree times a path

For any finite support \(X\subseteq T\square P\) of \(k\ge1\) vertices with nonnegative vertex weights, one can remove at most \(3\sqrt{k}\) support vertices so that every component of the induced support left over has at most half the total weight. Choose a weighted median row \(r\) in the path coordinate, so the weights strictly above and below it are each at most half. A row is heavy if it contains more than \(\sqrt{k}\) support vertices. If the median row is light, delete that row. Otherwise the consecutive heavy run containing \(r\) has length at most \(\sqrt{k}\). Remove the two light rows immediately outside this run (omit a row if beyond the path endpoint). Above and below the resulting middle strip the weights have the desired bound. In the strip project all its weights to \(T\), take a weighted centroid of the finite subtree spanned by its support, and delete its fiber in the strip. That fiber has at most one vertex per row. The remaining middle components project to branches of the tree after removing the centroid, each of at most half the middle weight. This proves the estimate, including arbitrary weights, non-product supports and the case where the centroid itself is outside the support.

The unweighted order \(O(\sqrt k)\) for a regular tree times \(\mathbb Z\) was already known; see [Benjamini–Schramm–Timár, “On the separation profile of infinite graphs,” §3, p. 648](https://ems.press/content/serial-article-files/29630?nt=1#page=10), citing Lemma 7.2 of [Benjamini–Schramm (1996)](https://doi.org/10.1007/s002220050109). The weighted form above is included to obtain the literal normalization after subdivision.

## 2. Exact constant one after fixed subdivision

Write \(G\) for the graph after length-\(L\) subdivision of a tree times a path, with maximum degree at most five in our family. Let \(S\subseteq V(G)\) have \(n\ge1\) vertices. If \(n<2L\), then \(G[S]\) is a forest (any cycle has length at least \(4L\)); at most one component has size above \(n/2\), and deleting one tree centroid from it suffices.

Suppose \(n\ge2L\), and consider the unique component \(C\) of \(G[S]\) with size above \(n/2\), if any. If \(C\) has no original vertices it lies in one subdivided edge and has at most \(L-1\) vertices, a contradiction. Let \(X\) be the set of its \(k\) original vertices. They are connected by complete subdivided edges in \(C\). A spanning tree of these connections uses \(k-1\) full length-\(L\) paths with disjoint interiors, so
\[
k\le 1+(|C|-1)/L\le 1+n/L\le 3n/(2L).
\]

Allocate the vertices of \(C\) to original vertices as follows. Each original vertex owns itself, each complete subdivided path has its interior split between its two endpoints at the midpoint, and each incomplete dangling segment is owned by its attached original vertex. These cases cover all of \(C\), because interiors of distinct subdivided edges have no connections. Use ownership counts as weights on \(X\) and apply §1, giving a cut \(Z\) of at most \(3\sqrt k\) original vertices. The weighted separators apply even if some edges of the original induced graph on \(X\) are absent as complete paths in \(C\): absence can only separate components further.

Delete \(Z\), and on each complete path with one endpoint in \(Z\) and the other surviving, also delete the internal vertex on the \(Z\)-endpoint's side adjacent to the midpoint ownership split. There is at most one additional deletion per path incident to \(Z\). Every remaining component containing an original vertex now consists only of vertices owned by originals of a single component of the original support minus \(Z\); its count is at most \(|C|/2\le n/2\). Each orphaned component with no original vertex lies in just one subdivided edge and has size at most \(L-1\le n/2\). Thus the number of deletions is at most
\[
(5+1)\,3\sqrt{k}\le 18\sqrt{3n/(2L)}\le \sqrt n
\]
for \(L=512\). The bound applies to each finite induced subset, and since the removal count is integral it includes the literal rounding down.

## 3. Limit identification and a finite-energy flow

Before subdivision the uniformly rooted limit is \(\mathcal C\square\mathbb Z\), where \(\mathcal C\) is the binary canopy tree with root height \(j\) above the leaves having law \(2^{-j-1}\). Indeed, the height of a uniform tree vertex has that limiting distribution and its fixed-radius ball agrees with the canopy ball once both its height and the test radius are fixed and \(m\) is large. The independent path coordinate of a uniformly chosen vertex converges locally to the line. Fixed subdivision preserves convergence, with a changed root law: any rooted local test sums over original vertices and over \(L-1\) interior positions on each original edge. Express the latter sum as half the sum over both oriented edges; both sums and the normalizing factor \(1+(L-1)\mathbb E(\deg)/2\) are bounded-radius statistics of the original uniformly rooted graphs. Thus every limit root lies in the same underlying length-\(L\) subdivision of \(\mathcal C\square\mathbb Z\).

To prove transience of \(\mathcal C\square\mathbb Z\), start at the canopy leaf \(v_0\) and integer coordinate zero. Let \(v_1,v_2,\ldots\) be its ancestor ray. For \(j\ge1\), the side subtree attached to \(v_j\) opposite \(v_{j-1}\) has \(N_j=2^{j-1}\) leaves, and these side subtrees are pairwise disjoint. Put \(w_j=\lceil2^{j/2}\rceil\) for \(j\ge2\); let \(\mu_j\) be uniform on \([-w_j,w_j]\cap\mathbb Z\), and set \(w_1=0,\ \mu_1=\delta_0\). Send the input unit from \((v_0,0)\) to \((v_1,0)\). Stage \(j\) moves the unit from \(\{v_j\}\times\mathbb Z\) with profile \(\mu_j\) to \(\{v_{j+1}\}\times\mathbb Z\) with profile \(\mu_{j+1}\):

1. At each integer coordinate \(z\) send \(\mu_j(z)\) down the side subtree and split it equally over its leaves. Energy is at most \(2\sum_z\mu_j(z)^2\): for total input \(b\), the splitting depth-\(d\) energy is \(b^2 2^{-d}\), including the first single edge.
2. On each leaf's line use the cumulative difference of the two profiles, divided by \(N_j\), as horizontal current. Its magnitude is at most \(1/N_j\), and at most \(2w_{j+1}+1\) horizontal edges per leaf are used, for energy \(O(w_{j+1}/N_j)\).
3. Gather the mass back to \(v_j\) at each coordinate with profile \(\mu_{j+1}\), by the reverse splitting currents. Send that profile across the spine edge \(v_jv_{j+1}\). These cost at most \(3\sum_z\mu_{j+1}(z)^2\).

The two vertical uses of the side tree may share edges, which costs at most twice the sum of their respective energies. Stages use disjoint edge sets, with their equal boundary profiles cancelling divergence. Total energy is bounded by a constant times
\[
1+\sum_{j\ge1}\left(\frac{1}{1+w_j}+\frac{1}{1+w_{j+1}}
                      +\frac{w_{j+1}}{2^{j-1}}\right)<\infty.
\]
The resulting unit flow proves transience by the electrical criterion. Fixed length-\(L\) subdivision multiplies its energy by \(L\), so the limit remains transient.

For completeness, both factors of the original product are recurrent (each successive edge of the canopy ancestor ray is a single-edge cut separating a finite set from infinity). The product is Liouville: use continuous-time jumps of rate one per edge, giving independent factor motions. In each recurrent factor the heat distributions from two starting vertices converge to each other in total variation: hit the second vertex almost surely, then apply the strong Markov property and bounded-time-shift continuity of the heat law as time grows. The latter is uniform over bounded shifts by uniformization, since the total variation distance of the corresponding Poisson clock laws tends to zero. The same convergence holds for the independent product. Hence any bounded harmonic function is constant. On a fixed subdivision a harmonic function interpolates linearly along each replacement edge and restricts to a harmonic function on original vertices, proving Liouville also after subdivision.

## 4. Priority and scope

[Benjamini–Schramm, *Recurrence of distributional limits of finite planar graphs* (2001)](https://arxiv.org/abs/math/0011019) is the original bounded-degree planar recurrence theorem; our finite graphs are not asserted planar. Benjamini–Schramm (1996) already have a transient Liouville graph of square-root separation, the comb times the line, as reported explicitly in [Benjamini–Schramm–Timár, p. 640](https://ems.press/content/serial-article-files/29630?nt=1#page=2). That pointwise property of an infinite graph does not imply that it occurs as a uniform-rooted limit of finite graphs with such separators; the two problems are distinct. Here the canopy product and the finite approximants give the local-limit counterexample directly, with the exact coefficient one. The standard canopy local limit itself is classical, e.g. [Curien, Chapter 5, §5.1](https://link.springer.com/chapter/10.1007/978-3-030-27968-4_5). A targeted search for the exact Q2.2 and this finite-limit example did not locate earlier publication of the counterexample.
