# A patch fusion inequality for Cartesian domination

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

For a finite simple graph \(G\), let \(\gamma(G)\) be its domination number, and use \(\square\) for the Cartesian graph product.

**Theorem.** Let \(\widehat G\) have distinct poles \(a,b\) and an interior vertex set \(I\) disjoint from them. Suppose no vertex of \(I\) has a neighbor outside \(I\cup\{a,b\}\), and that
\[
X=N_{\widehat G}(a)\cap I,\qquad Z=N_{\widehat G}(b)\cap I
\]
are both nonempty and disjoint. Fuse the whole patch \(I\cup\{a,b\}\) to one vertex \(r\), adjacent to the union of its exterior neighbors, to make \(G\); if the patch is connected this is ordinary graph contraction. Then for every finite graph \(H\),
\[
\gamma(\widehat G\square H)\ \geq\ \gamma(G\square H)+\gamma(H).  \tag{1}
\]
There is no restriction on an edge \(ab\), on the internal edges, or on how the poles' exterior neighbor sets overlap.

Assume in addition \(I=X\sqcup Z\) and each of \(X,Z\) contains a vertex universal in the induced graph \(\widehat G[I]\). Then
\[
\gamma(\widehat G)=\gamma(G)+1.                                    \tag{2}
\]
Consequently this inverse patch expansion preserves Vizing's domination property for every partner \(H\), and the \(H\)-specific deficit \(\gamma(G)\gamma(H)-\gamma(G\square H)\) cannot increase. Both statements iterate for arbitrary successive patch expansions. In particular the initial graph need not be known to satisfy Vizing for (1).

**Prior/scope.** This generalizes the size-drop calculation in [Pilipczuk–Pilipczuk–Škrekovski, 2012, §4 proof of Theorem 4.1](https://www.sciencedirect.com/science/article/pii/S0166218X12002466?dgcid=raven_sd_aip_email), which contracts a path \(a-x-y-b\) with degree-two internal vertices and proves the same \(\gamma(H)\) drop. That theorem's proof already covers ordinary triple edge subdivision and shared three-vertex star stems (take \(I=\{x,y\}\) and one pole as the newly added third vertex); neither of those is a new claim here. The larger patch condition permits arbitrary internal graphs and examples of minimum degree at least three, not covered by that local degree-two step. The [2012 Vizing survey](https://users.fmf.uni-lj.si/klavzar/preprints/VizingJGT.pdf) discusses domination-preserving vertex identifications, but here the base domination changes by one and the Cartesian cost changes by at least \(\gamma(H)\). [Davis's representative-cross projections](https://github.com/1337isnot1337/solved-conjectures/tree/394c5374087e9a33b3a3d2524955c0327978faab/results/vizing-representative-projections) use domination-preserving surjections, representative sections and multiplicative bounds; neither their principal theorem nor the accompanying weighted neighborhood-block criterion gives (1). Targeted primary, aiXiv, Hexagon and project searches located the exact earlier path case but no general two-pole theorem. This is not a proof of the unrestricted Vizing conjecture.

## Proof of the additive inequality

Let \(D\) dominate \(\widehat G\square H\). For each row \(v\), put \(D_v=\{h:(v,h)\in D\}\). Write
\[
W=D_a\cup D_b,\qquad C=D_a\cap D_b,\qquad P=\bigcup_{v\in I}D_v,
\]
and retain the exterior part \(D_0\) of \(D\), all rows outside the patch. In the contracted product begin with \(D_0\cup(\{r\}\times W)\). It dominates all exterior rows, because any old domination from inside their complement came from \(a\) or \(b\), and is conserved by the fused root. Let \(J\) be the coordinates \(h\) where \((r,h)\) is not yet dominated. After adding \(\{r\}\times J\) the constructed set dominates the entire contracted product.

For each \(h\in J\), neither \((a,h)\) nor \((b,h)\) could have been dominated by \(D_0\) or the two old pole rows: all such witnesses would survive as witnesses for \((r,h)\), since even an edge \(ab\) maps to equality. Hence at \(h\) the two poles genuinely require an interior witness each, one from \(X\) and one from \(Z\). They are distinct. Counting entries of \(D\) on the patch gives
\[
\begin{split}
|D|-\bigl(|D_0|+|W|+|J|\bigr)
 &= |C|+\sum_{v\in I}|D_v|-|J|\\
 &\ge |C|+|P|\ge |C\cup P| .
\end{split}
\]
The first inequality uses at least one entry for every coordinate of \(P\) and at least two for every coordinate of \(J\subseteq P\).

The set \(C\cup P\) dominates \(H\). Indeed let \(h\notin N_H[P]\). At this coordinate no interior vertex can be dominated by a selection in any interior row: same-column and same-row neighboring selections are both unavailable. All interior vertices then must be dominated from the two pole rows. A vertex in \(X\) requires \((a,h)\in D\), because it has no exterior neighbor and no \(b\)-edge; a vertex in \(Z\) likewise requires \((b,h)\in D\). Thus \(h\in C\). This pays at least \(\gamma(H)\) in the display and proves (1).

## Exact one-unit base change and breadth of the closure

The lower bound in (2) is (1) with \(H=K_1\). For the upper bound let \(D\) be a minimum dominating set of \(G\).
If \(r\in D\), replace \(r\) by both \(a,b\), which cover \(I=X\sqcup Z\) and retain every exterior domination of \(r\). If \(r\notin D\), at least one of its exterior neighbors in \(D\) belongs to one pole's neighborhood, say \(a\)'s. Keep \(D\) and add a vertex of \(Z\) universal in \(I\). It dominates \(I\) and \(b\), with \(a\) already dominated. The mirror case uses \(X\). This proves (2) and the deficit assertion.

For example \(I\) may be the join of two vertices with an arbitrary finite graph \(L\), split so that the two universal vertices go to opposite sides. A clique \(I=K_4\) with \(2+2\) split is already enough for a strict local scope separation. Start with \(K_{m,m}\), \(m\ge3\), whose Vizing property is classical (see [the 2012 survey, §8](https://users.fmf.uni-lj.si/klavzar/preprints/VizingJGT.pdf#page=20), mentioning complete bipartite factors). At each step split the exterior neighbors of a chosen root into two nonempty parts, one for each pole. All old exterior degrees are unchanged, the two new poles have degree at least three, and all interior vertices have degree four. After \(t\) steps there is a connected graph with no degree-two vertices, domination number \(t+2\), and treewidth at least \(m\) by minor monotonicity and its retained \(K_{m,m}\) minor. It satisfies the full product bound against arbitrary partners. Thus preservation is not restricted to the usual adjacent-degree-two patch nor to bounded domination number or bounded treewidth.

These examples also need not satisfy \(\gamma_f=\gamma\), where \(\gamma_f\) is fractional domination. More generally \(\gamma_f(\widehat G)\le\gamma_f(G)+1\) under the hypotheses of (2): start with a fractional dominating vector of \(G\) with root weight \(t_r\in[0,1]\), give each pole weight \(t_r\), and allocate total \(1-t_r\) between the two internal universal vertices, one in each pole side. Every interior row receives \(1-t_r\) from their universal weights plus \(t_r\) from its pole. Write \(b_a,b_b\) for the sums of the old fractional weights on the respective exterior neighbor sets. The two deficits \((1-t_r-b_a)_+\) and \((1-t_r-b_b)_+\) sum to at most \(1-t_r\), because \(b_a+b_b\ge 1-t_r\) by the old root constraint. Allocate the two universal weights to meet these deficits. All other constraints are preserved, and the total grows by one. Since \(\gamma_f(K_{m,m})=2m/(m+1)<2\) by regularity, the gap persists through all these expansions. This comparison is only to the fractional/packing sufficient conditions; no assertion is needed about the exact class of Barcalkin–German graphs.


## Extension: arbitrary many poles and overlapping interior neighborhoods

Let a patch have a set \(A\) of at least two poles and a nonempty interior \(I\). As before, the interior has no other exterior neighbors. Assume only that **no interior vertex sees every pole, and no pole sees every interior vertex**. Fuse the patch to one root \(r\) with the union of its exterior neighbors. Then the exact additive bound (1) still holds for every \(H\).

Here use \(W=\bigcup_{a\in A}D_a\) and \(C=\{h:h\text{ occurs in at least two distinct pole rows}\}\), so \(\sum_{a\in A}|D_a|-|W|\ge |C|\). If the fused row is undominated at \(h\), every old pole needed an interior neighbor at that coordinate, and the first assumption implies at least two interior entries there. Thus the same accounting saves at least \(|P\cup C|\). If \(h\notin N_H[P]\), all interior vertices require pole-row domination at \(h\); the second assumption forces at least two pole entries, so \(h\in C\). This proves the drop without requiring disjoint pole neighborhoods or restrictions on edges among the poles.

A sufficient condition for the exact base change (2) is that two specified poles together dominate all patch vertices and all its exterior neighbors, and that for every pole \(a_i\) some interior vertex is universal in \(I\) and adjacent to all poles except \(a_i\). If the contracted root is chosen in a dominating set, replace it by the two specified poles. If it is not chosen, at least one \(a_i\) is already dominated externally, so adding its corresponding universal interior vertex covers every other pole and all of \(I\). The converse follows again from (1) with a one-vertex partner.

For a direct genuinely multi-pole example, use \(k\ge3\) poles \(a_i\) and \(k\) interiors \(x_i\), each group complete, and every cross-edge except \(a_ix_i\). The exterior edges are distributed arbitrarily between two of the poles. All sufficient conditions hold, and every pair of poles shares \(k-2>0\) interior neighbors, so the disjoint-two-pole formulation cannot express this patch. At \(k=3\) the patch is the octahedron graph, with minimum degree four even before adjoining any exterior edges.
