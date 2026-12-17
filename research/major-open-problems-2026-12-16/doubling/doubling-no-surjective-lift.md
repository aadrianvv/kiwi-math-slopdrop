# Nonnegative Ollivier curvature need not lift to any triangle-free locally surjective extension

Research draft, 17 December 2026. This is a route obstruction, not a counterexample to volume doubling or diffusion. Compare the earlier star-bijective obstruction in doubling-no-triangle-free-cover.md and the Petersen-product auxiliary-kernel obstruction in [the Kiwi branch](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/work-research-hutchcroft-munch/research/hutchcroft-munch/extensions.md). The new example allows arbitrary fiber multiplicities, edges within fibers, and reweighting, while imposing a local surjectivity condition, not merely a coarse metric comparison.

## 1. Statement

There is an infinite, connected, locally finite simple graph \(G\) of bounded degree with nonnegative Ollivier curvature for the half-lazy simple random walk and with the following property. Let \(L\) be any connected locally finite triangle-free simple graph, and \(\pi:L\to G\) a vertex map satisfying:

* Each edge of \(L\) projects to an edge or a point of \(G\).
* For each \(u\in L\) and each \(y\sim_G\pi(u)\), there is at least one \(v\sim_Lu\) with \(\pi(v)=y\). This is local surjectivity. Since \(G\) is connected, a nonempty such map is onto.

Then **no** full-support nearest-neighbor Markov kernel \(P\) on \(L\), holding permitted, has nonnegative Ollivier curvature for \((I+P)/2\), provided either:

1. every fiber of \(\pi\) is finite, with no uniform bound needed; or
2. \(\inf_{u\sim_Lv}P(u,v)>0\).

Full support means \(P(u,v)>0\) in every direction of every edge; the allowed holding rates include zero. No reversibility, equal row escape rates, or compatibility with the original kernel is required. In particular extra rungs between copies of a vertex and multiple incidences over any edge are permitted. The obstruction applies to odd as well as bipartite triangle-free lifts.

## 2. Construction and all curvature certificates

Take a finite simple 4-regular graph \(B\) of girth at least 5 with 26 vertices and 52 edges. Explicitly the two parts are the one- and two-dimensional linear subspaces of \(\mathbb F_3^3\), with inclusion as adjacency. There are \((3^3-1)/2=13\) points and 13 planes by duality, each incident with \((3^2-1)/2=4\) objects of the other part. Two distinct points span a unique plane, excluding 4-cycles; bipartiteness excludes triangles.

Retain every edge of \(B\); call its vertices core vertices. Add \(c=50\) new auxiliary vertices for each edge, each adjacent to its two core endpoints and no other core vertices. Make the entire set of \(52c\) auxiliary vertices **one clique**, including all cross-edge pairs. Call the resulting finite graph \(F\), and set \(G=F\square\mathbb Z\). A core vertex now has degree \(a=4c+6=206\), an auxiliary vertex degree \(b=52c+3=2603\). In each axial layer, \(B\) is an induced subgraph. We verify the half-lazy curvature edge by edge.

* On an axial edge, translate the whole lazy measure one step, at cost one.
* On a core edge \(xy\), both degrees are \(a\). At denominator \(2a\), cancel one unit at each endpoint and each of their \(c\) common auxiliaries. Send \(a-1\) remaining holding units at \(x\) to \(y\). Match the \(3c\) remaining auxiliary neighbors on the two sides at cost one each, the two axial neighbors to their counterparts at cost one each, and the three other core neighbors on each side arbitrarily at cost at most three each. Total cost at most \(a-1+3c+2+9=366\le2a\).
* On a core–auxiliary edge, it suffices to couple even the ordinary nonlazy kernels at cost at most one (then use the holding half jointly). First fix the common auxiliary mass \((4c-1)/b\). Couple the rest arbitrarily. Pairs of auxiliary vertices in the layer cost at most one and all pairs cost at most three via the original edge. The mass of pairs not both auxiliary in that layer is at most \(6/a+4/b\), by the two nonlazy marginals. Therefore cost is at most \(1-(4c-1)/b+2(6/a+4/b)<1\), since \(a(4c-9)>12b\).
* On an auxiliary–auxiliary edge the same ordinary coupling cancels at least \((52c-2)/b\) common auxiliary mass, while the exceptional probability is at most \(8/b\); thus cost is at most \(1-(52c-2)/b+16/b<1\).

The exact same graph without the \(\mathbb Z\) factor is a finite example: omit axial moves, reduce \(a,b\) by two and replace the two exceptional numerators \(6,4\) by \(4,2\) respectively. The infinite example itself has linear volume growth and is a bounded product extension of \(\mathbb Z\).

## 3. An increasing sequence of incoming rates

Fix one axial layer throughout. For a lift \(u\) of a core vertex \(x\), and a core neighbor \(y\) in that layer, put
\[
 p_u(y)=\sum_{v:\pi(v)=y}P(u,v),\qquad s_u=\sum_{z\sim_B x}p_u(z).
\]
All four summands in \(s_u\) are positive by full support and local surjectivity.

For any adjacent \(u,v\) over a core edge \(xy\), define a potential on \(N_L(u)\cup N_L(v)\), which includes both endpoints. The two open neighbor sets are disjoint by triangle-freeness. On \(N_L(u)\) use:
* \(-1\) at all neighbors projecting to a core neighbor of \(x\) other than \(y\);
* \(1\) at all neighbors projecting to \(y\);
* \(0\) on the rest.

On \(N_L(v)\) use \(0\) at all neighbors projecting to \(x\), and \(1\) on the rest. In particular \(g(u)=0,\ g(v)=1\).

This prescription is 1-Lipschitz in the full metric. Only pairs of values \(-1,1\) need checking. Within \(N_L(u)\) they cannot be adjacent by triangle-freeness. Across the sets, a \(-1\) point projects to a core \(z\sim_B x,\ z\ne y\). A \(1\) point in \(N_L(v)\) projects to one of the following:
* \(y\) itself, not equal or adjacent to \(z\) since \(B\) has no triangles;
* another core neighbor \(z'\ne x\) of \(y\), neither equal nor adjacent to \(z\) by the absence of 3- and 4-cycles in \(B\);
* an auxiliary of an edge incident to \(y\), not adjacent to \(z\) because \(z\not\sim_B y\);
* an axial neighbor of \(y\), in a different layer and with a different core label from \(z\).

In every case the two projections are neither equal nor adjacent, so even a rung or arbitrary added incidence cannot join them. Extend by \(g(w)=\min_a(g(a)+d_L(w,a))\) over this finite prescribed set.

For \(Q=(I+P)/2\), nonnegative curvature on \(u,v\) implies \(Qg(v)-Qg(u)\le1\), or \((P-I)g(v)\le(P-I)g(u)\). The two sides are \(-p_v(x)\) and \(2p_u(y)-s_u\). Hence
\[
 s_u\le 2p_u(y)+p_v(x). \tag{1}
\]
The triangle-free assumption matters precisely because the same auxiliary neighbor of the projected endpoints cannot be a single common lifted neighbor assigned two different values.

Start from any lifted core edge \(u,v\) over \(x,y\). Among the three core neighbors \(z\ne x\) of \(y\), choose one minimizing \(p_v(z)\), and choose a neighbor \(w\) of \(v\) over it. Applying (1) to \(v,w\) gives
\[
 p_w(y)\ge s_v-2p_v(z)
 \ge p_v(x)+(3-2)p_v(z)>p_v(x).
\]
Repeat forever using the last edge. All vertices remain over the fixed finite core \(B\) in one layer. In case 1 there are only finitely many possible pairs (lifted endpoint, preceding core label), impossible with strictly increasing incoming probabilities. In case 2 the increase is at least \(\inf_{a\sim b}P(a,b)>0\) at every step, also impossible since every incoming probability is at most one. This proves the theorem.

Only surjectivity onto all four **core** directions was used once a lift over that layer is reached. The proof does not exclude coarser models with projected edges of base length two, star-incomplete lifts, or quotient contractions. It is not a universal impossibility of triangle-free coarse simulation.

## 4. Comparison: the Petersen argument with lift holding

This shorter check is an adaptation of the branch's existing Petersen-times-triangle obstruction to arbitrary holding upstairs, **not** the new example above. Let \(G_0=\mathrm{Petersen}\square K_3\) and form its reflexive bipartite double copy: an edge joins opposite parity copies whenever the base points are equal or adjacent. The branch gives the base curvature and the failure of every full-support distance-one auxiliary kernel.

On a bipartite edge \(u,v\) with a nonempty \(S\subset N(u)\setminus\{v\}\), put \(T=N(S)\cap N(v)\), and use the potential \(-1\) on \(S\), 1 on \(N(u)\setminus S\), 0 on \(T\), 2 on \(N(v)\setminus T\). Since \(u\in T,\ v\notin S\), the endpoint difference is one. Distances across the two parts are odd, hence at least three from \(S\) to \(N(v)\setminus T\); distinct points in the same part have distance at least two. This is therefore 1-Lipschitz and extends as above. Writing \(t_u=1-P(u,u)\), nonnegative half-lazy curvature requires
\[
 P_u(S)-P_v(T)\le (t_u-t_v)/2 .
\]
For \(u=(a,i,\epsilon)\), \(v=(b,i,1-\epsilon)\) across a Petersen edge \(ab\), take \(S\) to be the two other Petersen neighbors in that opposite parity layer. Then \(T=\{u\}\) by the lack of triangles and quadrilaterals in the Petersen graph. Sum over all directed Petersen edges and both parities with \(i\) fixed. The right side cancels. Every positive transition along those Petersen directions occurs twice with positive sign and once with negative sign on the left, a contradiction. The main theorem is genuinely different in allowing arbitrary nonbipartite extra incidences and multiplicities over the prescribed stars.
