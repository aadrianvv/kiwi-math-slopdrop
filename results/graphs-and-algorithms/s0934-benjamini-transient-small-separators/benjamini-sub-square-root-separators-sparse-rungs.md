# Transient canopy limits with separators nearly of order \(n^{1/3}\)

Research draft, 18 December 2026. This strengthens the companion answer to [Benjamini, *Euclidean vs Graph Metric*, 16 July 2012, §2 and Question 2.2, pp. 2–3](https://www.wisdom.weizmann.ac.il/~itai/erd100.pdf#page=3). The question asks for recurrence of uniform-root local limits of finite graphs of bounded degree whose every vertex subset of size \(n\) admits a separator of size at most \(\sqrt n\), leaving components of size at most \(n/2\). The companion used a full tree–path product. Here sparse tree rungs give a qualitatively smaller separator, with the same transience conclusion.

**Theorem.** For every \(a>2\) there are finite connected simple graphs of maximum degree at most five with a Benjamini–Schramm limit that is almost surely transient, and with the following uniform bound: every vertex subset of size \(n\ge 1\) has a separator of size
\[
 \min\{\sqrt n,\ C_a n^{1/3}(\log(n+2))^{a/3}\}
 \tag{1}
\]
leaving components of size at most \(n/2\). In particular the separators can be \(o(n^{1/2})\), or \(O(n^{1/3+\varepsilon})\) for any specified \(\varepsilon>0\). No optimality at exponent \(1/3\) is asserted.

More generally, let \(\ell_j\) be nondecreasing powers of two, indexed by \(j\ge1\), with \(\ell_j\le2^j\) and
\[
 \sum_{j\ge1}\sqrt{\ell_j/2^j}<\infty.
 \tag{2}
\]
The unsubdivided graphs below have transient local limit and uniform separation bound
\[
 C\inf_{H\ge1}\{2^H+\sqrt{n/\ell_H}\}.
 \tag{3}
\]
Every fixed uniform subdivision has this same order bound with an absolute constant multiplier. If the bound in (3) is \(o(\sqrt n)\), a sufficiently long fixed subdivision also enforces the exact \(\sqrt n\) bound for **every** \(n\). All bounds hold on induced subgraphs; it is then immediate that they also hold when edges of the induced graph are omitted.

**Prior.** The classical \(O(\sqrt n)\) separators of a tree times a line are discussed in [Benjamini–Schramm–Timár 2012, §3, p. 648](https://ems.press/content/serial-article-files/29630?nt=1#page=10), citing [Benjamini–Schramm 1996](https://doi.org/10.1007/s002220050109). The latter already has a transient, Liouville comb times a line with square-root separation, not the present family of counterexamples as finite uniform-root limits with uniformly sub-square-root separators. The finite-tree canopy local limit is standard (e.g. [Curien, *Planar Local Graph Limits*, §5](https://doi.org/10.1007/978-3-030-27968-4_5)). Here the improvement comes from sparse *nested* rungs and an upper bound applying to every finite subset, not just to complete rectangular test sets.

## 1. The finite graphs and their limit

Let \(T_h\) be the full binary tree of height \(h\) and give each vertex its height above the leaves. Take vertex set \(T_h\times([-M_h,M_h]\cap\mathbb Z)\), where \(M_h=2^{2h}\). Use every horizontal nearest-neighbor edge in each integer line. If \(xy\) is a tree edge of upper height \(j\), use the vertical edge \((x,z)(y,z)\) exactly when \(z\equiv0\pmod{\ell_j}\). The graph is connected, since its zero row contains the full tree, and its degree is at most five.

At a uniform vertex the two coordinates are independent. Its height converges in law to \(P(J=j)=2^{-j-1}\) for \(j\ge0\); conditional on a fixed height, every fixed tree neighborhood agrees for large \(h\) with the corresponding neighborhood in the binary canopy tree \(\mathcal C\). Relative to the second coordinate of the root, the rung residues observed up to height \(K\) are those of one common uniformly distributed residue mod \(\ell_K\), restricted mod the smaller \(\ell_j\)'s. This follows from uniformity on a long integer interval, and the probability of lying within any fixed distance of its ends tends to zero. For a fixed neighborhood radius, first bound the root height (its tail is uniformly geometric), then only a fixed finite \(K\) can be seen. Thus the local limit is the graph on \(\mathcal C\times\mathbb Z\) with these horizontal edges and coherent uniform residue classes
\[
 \mathcal R_j=\{z:z\equiv\phi_j\pmod{\ell_j}\},\qquad
 \phi_{j+1}\equiv\phi_j\pmod{\ell_j},
 \tag{4}
\]
independent of the tree root law. One can sample the phases by reducing a Haar-uniform dyadic integer. Each phase realization gives a connected graph: use a common site in the progression of the largest height met on the finite tree route, moving horizontally as necessary.

## 2. Finite-energy unit flow

Fix any coherent phase realization. From a canopy leaf \(x_0\) let \(x_j\) be its ancestor of height \(j\). For each \(j\ge1\), the child subtree of \(x_j\) not containing \(x_{j-1}\) has \(N_j=2^{j-1}\) leaves, and these side subtrees are pairwise disjoint. Let \(W_j=\lceil\sqrt{2^j\ell_j}\rceil\), and let \(q_j\) be the uniform probability on \(\mathcal R_j\cap[-W_j,W_j]\). Since \(W_j\ge\ell_j\), this set is nonempty, and
\[
 \sum_z q_j(z)^2\le C\ell_j/W_j.
 \tag{5}
\]
Start by any finite flow from \((x_1,0)\) to the injection profile \(q_1\) on the line of \(x_1\).

Stage \(j\) transports the profile \(q_j\) on the line of \(x_j\) to \(q_{j+1}\) on the line of \(x_{j+1}\) as follows. At each \(z\) with nonzero \(q_j(z)\), split that mass evenly down the side subtree to its \(N_j\) leaves. These vertical edges are all available, since \(z\in\mathcal R_j\) belongs to every lower progression. On each leaf line use current
\[
 \frac1{N_j}\sum_{s\le z}(q_j(s)-q_{j+1}(s))
\]
on the horizontal edge from \(z\) to \(z+1\). The divergence is the required difference of profiles and the prefix difference is bounded by one. Then gather all leaf mass upward to the line of \(x_j\), now using the new profile at sites of \(\mathcal R_{j+1}\subseteq\mathcal R_j\); the same lower rungs are again available. Finally cross the spine edge to \(x_{j+1}\) at those sites.

Each split or gather of mass \(u\) at one site costs at most \(2u^2\), since the number of parallel branches doubles at each depth. If the up and down flows overlap, the squared combined current is at most twice the sum of squares. The horizontal cost is at most \((2W_{j+1}+1)/N_j\) since \(W_j\le W_{j+1}\) and the current on any leaf edge is at most \(1/N_j\). The spine cost is \(\sum_z q_{j+1}(z)^2\). Thus the stage energy is bounded by
\[
 C\left(\frac{\ell_j}{W_j}+\frac{\ell_{j+1}}{W_{j+1}}+\frac{W_{j+1}}{2^j}\right)
 \le C'\left(\sqrt{\ell_j/2^j}+\sqrt{\ell_{j+1}/2^{j+1}}\right).
\]
Apart from the finite initial injection, different stages use disjoint edges, and their divergences cancel at consecutive profiles. Equation (2) gives a finite-energy unit flow to infinity, so the limit is transient for every coherent phase. This argument is about the walk on the ordinary unweighted graph.

## 3. A separator for every weighted subset

We show a stronger finite lemma. Give a finite subset of vertices any weights at least one, let \(n\) be their total, and put zero weight off the subset. The components to balance are those of the graph induced on the subset. Fix \(H,r\ge1\) integers, and choose a weighted median row \(z_0\), so rows strictly above and below each have at most half the weight. Among the \(r\) rows \(z_0-r,\dots,z_0-1\) there is a row of weight at most \(n/r\); choose one. Do the same strictly above, counting any out-of-range rows as empty. Delete the subset vertices of both rows, at total cost at most \(2n/r\). The outer strips already have the required balance. The only strip still to consider lies between the two rows and has coordinate length at most \(2r\). The horizontal edges are nearest-neighbor and vertical edges preserve the row, so no path can circumvent the deleted rows.

In the central strip, aggregate its vertex weights onto the tree-coordinate vertices, choose a weighted centroid \(x\) of the finite tree, and write \(j\) for the height of \(x\). As usual, such a centroid exists by moving into a branch of weight strictly more than half until there is none. Each branch of the tree minus \(x\) then has at most half the central weight.

* If \(j\ge H\), all vertical edges incident to \(x\) can occur only in rows of \(\mathcal R_j\), since their upper heights are \(j\) or \(j+1\). Delete the column vertices above \(x\) in these rows of the central strip. There are at most \(1+2r/\ell_H\). The remaining components outside that column project into single centroid branches. The isolated pieces of the column can be balanced by deleting, if present, the vertex at one weighted median row of that column.
* If \(j<H\), take the full descendant tree \(Q\) of the height-\(H\) ancestor of \(x\), using the whole tree if no such ancestor exists. If \(Q\) is proper, its unique edge to the outside has upper height \(H+1\). Delete its endpoint vertices on the \(Q\) side at the active rows of the strip, again at most \(1+2r/\ell_H\). The outside of \(Q\) lies in a single branch of the tree minus \(x\), hence has at most half the central weight. In the \(Q\) strip, delete one weighted median row at cost at most \(|Q|\le 2^{H+1}-1\). This balances all remaining components inside \(Q\).

Consequently the separator cost is at most \(C(n/r+r/\ell_H+2^H)\), with every surviving component of weight at most \(n/2\). Take \(r=\lceil\sqrt{n\ell_H}\rceil\) and infimize over \(H\), to obtain (3), including arbitrary weights on the supported vertices.

For the theorem choose \(\ell_j\asymp 2^j/(j+1)^a\): a precise monotone dyadic choice has exponent \(\max(0,\max_{1\le i\le j}\lfloor i-a\log_2(i+1)\rfloor)\). Then (2) holds and \(\ell_j\le2^j\). Take \(H\ge1\) with \(2^H\) within a constant factor of \(n^{1/3}(\log(n+2))^{a/3}\). Because \(H\asymp\log(n+2)\) for large \(n\), both terms of (3) are of that same order. The alternative \(\ell_j=2^{\lfloor\gamma j\rfloor}\), \(0<\gamma<1\), gives \(O(n^{1/(2+\gamma)})\) directly.

## 4. Exact small-set normalization by subdivision

Subdivide every edge into \(L\) edges for one fixed integer \(L\). This preserves a local limit (the old-root law stays uniform conditional on being old, and the internal-root law is obtained by sampling a uniform edge with its degree-biased endpoint law, then a uniform internal position). More explicitly, every bounded-radius root statistic in the subdivision is a sum of one bounded-radius function over old vertices and fixed, finitely many terms over oriented old edges, with a factor \(1/2\) after summing both orientations. Dividing by \(|V|+(L-1)|E|\) proves convergence via the old local limit and the bounded degrees. The resulting law is supported on subdivisions of connected graph realizations from §1; possible degree/root bias does not affect their transience. A uniform subdivision multiplies the energy of a propagated old flow by \(L\).

For a subset of \(n\ge 2L\) vertices in the subdivision, all components of size at most \(n/2\) can be left untouched. If a larger component exists it contains old vertices, since otherwise it is a path of at most \(L-1\) internal vertices. Assign each of its vertices to an old owner: old vertices own themselves, vertices of a complete subdivided edge are assigned by two consecutive halves to its endpoints, and any dangling incomplete edge segment is assigned to its attached old endpoint. Every included vertex lies in one of these cases by connectedness. Apply the weighted base separator, with the owner counts as weights, to the set of old vertices in this component. This costs at most the bound (3) with parameter \(n\), either by using the actual total weight and monotonicity or by inspecting the estimates of §3. Delete the selected old vertices. For every complete edge with one selected and one surviving endpoint, also delete, if necessary, the first internal vertex on the **selected** owner's side at the interface with the surviving owner's segment. This ensures no fragment owned by a deleted vertex remains attached to any surviving owner. There are at most five extra deletions per selected old vertex, and the entirely orphaned fragments each have at most \(L-1\le n/2\) vertices. Any remaining component with an old owner consists only of vertices owned by a single surviving weighted base component, and hence has at most \(n/2\) vertices. If the selected owner held no internal vertex on one edge, that endpoint's deletion already suffices there.

The resulting bound for \(n\ge2L\) is at most six times the bound (3), independently of \(L\). If \(n<2L\), the subdivided graph restricted to these vertices is a forest (original graphs are simple, and a cycle has length at least \(3L\)); at most one centroid deletion in its unique oversized component suffices. For the chosen logarithmic rate, choose \(2L\) beyond the threshold after which the bound six times (3) is at most \(\sqrt n\). The forest case also has the exact bound for every \(n\ge1\) (enlarge \(C_a\) for the logarithmic bound there if necessary). This proves (1) and ensures the literal normalization in Question 2.2.
