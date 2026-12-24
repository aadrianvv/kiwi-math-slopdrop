# Arbitrarily long degree-two paths in all strictly transient bounded-degree branching-walk traces

**Theorem.** Let \(G\) be an infinite connected unweighted graph of maximum degree \(D<\infty\), and let \(\rho\) be the simple random walk spectral radius. For a branching random walk with fixed offspring law of mean \(m>1\) satisfying the strict inequality \(m\rho<1\), on survival almost surely its edge trace has simple paths of every finite length whose internal vertices have trace degree two, arbitrarily far from the start. In fact every infinite component after deleting any finite set of trace vertices has this property. In particular these traces and all such components are amenable and have SRW spectral radius \(1\).

This gives the affirmative strict-transient bounded-degree regime of [Benjamini–Müller Question 4.4, first circulated 2010 and published 2012, PDF p. 14](https://ems.press/content/serial-article-files/29618?nt=1#page=14). It requires neither transitivity nor unimodularity. Their Lemma 3.6 forces a long degree-two segment with positive probability, with no uniform bound over roots; their Corollary 3.8 gives the almost-sure URG result including criticality. We retain their local path-forcing idea but add a uniform estimate for avoidance by all particles outside a chosen descendant subtree. We do not address \(m\rho=1\), unbounded base degrees, or the strong recurrence of a second BRW on a trace (Conjecture 4.6). For a trace this last assertion is not a formal consequence of finding long segments without uniform coverage.

## 1. Uniform walk estimates and independent family intersections

Write \(d(x)\) for vertex degree and \(P\) for the transition operator on \(\ell^2(G,d)\), of norm \(\rho\) by the usual reversible spectral formula. Cauchy–Schwarz gives \(p^j(x,y)\le\sqrt D\,\rho^j\). It also gives the uniform volume lower bound
\[
 |B(x,j)|\ge D^{-1}\rho^{-2j},
\]
since \(\sum_y p^j(x,y)=1\), the support lies in the ball, and \(\sum_y p^j(x,y)^2/d(y)\le\rho^{2j}/d(x)\). Conversely a ball of radius \(u\) has at most \(D^{u+1}\) vertices (here \(D\ge2\)). For a fixed finite set \(Q\), if \(d_G(x,Q)\ge R\), the many-to-one bound on any descendant visiting \(Q\) is
\[
 {\mathbb P}_x(\text{some visit to }Q)
 \le |Q|\sqrt D\,\frac{(m\rho)^R}{1-m\rho}.                                   \tag{1}
\]
Indeed the \(j\)-th generation expected count there is \(m^j P^j(x,Q)\), zero for \(j<R\). This proves local transience as well.

For two independent spatial walks \(X,Y\) started at the same vertex \(z\), one has, uniformly in \(h,\ell,z\),
\[
 \Pr\bigl(d_G(X_h,Y_\ell)\le u\bigr)
 \le C_{D,\rho}D^u\rho^{h+\ell}.                                              \tag{2}
\]
Indeed pointwise \(\mathbf 1_{\{d_G(x,y)\le u\}}\le D^u\sum_{s=0}^{u}p^s(x,y)\) by a shortest path. Reversibility gives
\[
 \sum_{x,y}p^h(z,x)p^s(x,y)p^\ell(z,y)
 \le D\sum_{x,y}p^h(z,x)p^s(x,y)p^\ell(y,z)
 =D\,p^{h+s+\ell}(z,z),
\]
and the \(s\)-sum is geometric. The case \(\ell=0\) treats proximity to the starting point.

For independent BRWs started at any fixed two vertices \(x,y\), the expected total number of pairs of particles with equal locations, summed over all pairs of generations, is at most
\[
 D\sum_{i,j\ge0}m^{i+j}p^{i+j}(x,y)<\infty.
\]
Use the same reversibility comparison pointwise in \(x,y\), then the heat-kernel bound. Thus the two traces have finitely many common vertices a.s. This strict-case fact is already noted in [Hutchcroft, Lemma 3.5 and its final sentence, PDF pp. 14–15](https://arxiv.org/pdf/1910.01018#page=14). In particular, conditional on the genealogy and spatial labels through a fixed generation, the traces of its finitely many descendant families have pairwise finite intersections almost surely: they use independent future genealogies and jumps given those starting positions, not independently distributed starting positions.

## 2. A uniformly positive chance of a clean segment near every spine time

Let \(q\) be the extinction probability, and condition the BRW on survival. Follow the first child, in a fixed ordering, whose genealogy survives at each step; for \(q=0\) this is simply the first-child ray. Spatial labels \((w_j)_{j\ge0}\) on this distinguished ray are ordinary SRW, since selection uses only reproduction. At any spine vertex, its offspring count has the law conditioned on continuation of survival, with expectation at most \(m/(1-q)\). Conditional on this count and child survival indicators, the off-spine child trees are conditionally independent ordinary trees conditioned on their indicated survival statuses. Expected \(\ell\)-generation sizes under any such conditioning are at most \(m^\ell\) divided by the probability of that status; only statuses of positive probability occur. Thus for every ancestor, given the spatial spine, the summed expected sizes in its off-spine child families at genealogical distance \(\ell\ge1\) from that ancestor are bounded by \(C_m m^{\ell-1}\), with a finite constant depending on the law. Each counted particle's spatial marginal follows \(P^\ell\) from the ancestor; relative to the future spine its labels use independent transitions after the split. These facts follow directly from the Galton–Watson branching decomposition conditioned on each child’s extinction or survival; all jump variables are independent of these events.

Fix the desired length \(L\ge2\). Choose a large integer \(H\), choose \(R=\lceil K\log(H+1)\rceil\) with \(K>2/|\log(m\rho)|\), and then choose an integer \(u=O(\log H)\) so that
\[
 D^{-1}\rho^{-2u}>(H+1)D^{2R+L+1}.
\]
At every deterministic \(k\ge H\), select a vertex \(v\in B(w_k,u)\) outside all the radius-\((2R+L)\) balls centered at \(w_{k-H},\ldots,w_k\). Such a vertex exists by the two volume bounds. Use any fixed enumeration to select it and then a geodesic \(x_0=w_k,\ldots,x_b=v\). In particular \(2R+L<b\le u\). Put \(Q=\{x_{b-R-L},\ldots,x_{b-R}\}\), the vertices of the prospective \(L\)-edge segment. Every point of \(Q\) has distance at least \(R\) from those \(H+1\) spine vertices, \(Q\subseteq B(w_k,u)\), and \(d_G(v,Q)=R\). Selection depends only on the indicated spine labels.

Call “outside” all genealogy except the descendant subtree begun at spine vertex \(k\) (the initial \(w_k\) is harmless). This includes the earlier spine vertices and all their off-spine families, over their entire lifetimes. Under the survival-conditioned law the probability that this outside trace visits \(Q\) is at most
\[
 C(L+1)H(m\rho)^R+C' D^u\rho^H.                                               \tag{3}
\]
For the last \(H\) ancestors the spine itself avoids \(Q\). Conditional on the spatial spine prefix, the expected off-spine hits of \(Q\) due to each such ancestor are bounded by summing \(C_m m^{\ell-1}\sqrt D\,\rho^\ell\) over \(\ell\ge R\), and then over \(Q\), because the conditional starting points are far and the off-spine jumps are independent of that prefix. For older ancestors, average without conditioning on the spine prefix, using \(Q\subseteq B(w_k,u)\). Conditional on the ancestor’s spatial start and the reproduction, an off-spine particle at distance \(\ell\) and the spine at age \(h=k-j>H\) have jointly independent SRW transitions from that ancestor along their respective paths; selection of the ray uses only reproduction. Apply (2), and sum \(C_m m^{\ell-1} C_{D,\rho}D^u\rho^{h+\ell}\) over all \(\ell\ge1,h>H\). Proximity of an older spine label itself is bounded by (2) with \(\ell=0\). This proves (3), uniformly over \(k\) and the root. Both terms tend to zero as \(H\to\infty\), since \(u=O(\log H)\). Fix \(H\) with the total at most \(1/2\), and also with the right side of (1) for \(|Q|=L+1\) at most \((1-q)/2\).

Conditional on the entire outside genealogy, its labels, and the spine prefix to vertex \(k\), the descendant tree at that vertex has the original law conditioned on survival, with fresh independent jumps. This is the branching property under the first-surviving-child selection: the sibling information prescribes the chosen child’s survival, but imposes no further condition on its descendants. On the outside-avoids event, force each individual in that subtree up to generation \(b-1\) to have exactly \(a\) children, for any fixed \(a\ge1\) of positive offspring probability, and all their jumps to follow the selected geodesic to \(v\). The unconditional probability of this finite forcing is uniformly positive since \(b\le u\), offspring count \(a\) is fixed, and each jump costs at most a factor \(D\) in reciprocal probability. From \(v\), every one of the at most \(a^u\) terminal families avoids \(Q\) independently with probability at least \(1/2\) by (1), and the first terminal family can be required also to survive, with probability at least \((1-q)/2\). This yields a uniform positive probability for the forcing-and-avoidance event even after conditioning the original chosen subtree to survive. No vertex of \(Q\) is then visited except by the forced geodesic, so its consecutive edges occur in the full trace and each internal degree is exactly two. This explains why the annealed uniform bound (3) suffices even though it is not asserted conditional on an arbitrary fixed outside trace.

Consequently, for each fixed \(L\) there is \(c_L>0\), independent of the ambient starting vertex, with probability at least \(c_L\) of a successful segment at every \(k\ge H\), conditional on survival at the original start. No independence across \(k\) is claimed. The probability of success for infinitely many \(k\) is at least \(c_L\) by taking decreasing unions of tails of these events. On those successes the segments leave every finite set, since \(w_k\) eventually leaves every finite set and \(u\) is fixed.

## 3. Upgrade to almost sure, and every component

At any fixed generation \(N\), condition on the revealed reproduction and locations up to that generation. The \(Z_N\) future families each have probability at least \((1-q)c_L\) to survive and create such segments arbitrarily far away in their own traces. Their future randomness is conditionally independent. On survival \(Z_N\to\infty\) a.s. (the usual Galton–Watson fact; with \(q>0\) use the extinction-probability martingale \(q^{Z_N}\), and with \(q=0\) the nondecreasing population cannot stay forever at a finite level). Hence with probability one on survival some family has that property. To spell out the limiting argument, the event that no generation has a successful family is contained, for each \(N\), in the event of no successful \(N\)-family; intersect with \(Z_N\ge M\) and use the uniform bound \((1-(1-q)c_L)^M\), then send \(N\to\infty\) and \(M\to\infty\). At any fixed generation each family's trace meets the other finitely many family traces in finitely many vertices by §1, and the pre-generation trace is finite. Thus all but finitely many spatially escaping segments of a successful family remain unaffected in the full trace. Apply this to countably many \(L\).

The same property holds simultaneously for the traces of all surviving descendant families, by conditioning at the countably many genealogical vertices. If a finite vertex set is deleted from the full trace, take a generation after the final visit to that set, which exists by local transience. Each ensuing family lies in just one remaining component. Every infinite component contains a surviving family because there are finitely many families at that generation and extinct ones have finite traces. Its surviving family supplies the same segments, unaffected far away by all other families and the past as above. This holds for every finite set, since there are only countably many finite vertex subsets of the ambient graph.

The internals of these paths give Følner sets with two boundary edges and arbitrarily many vertices. For the spectral claim, restricting SRW to \(L-1\) internal path vertices and killing on exit gives top eigenvalue \(\cos(\pi/L)\); the spectral radius of the containing graph is at least this, hence is \(1\). This proves both asserted properties. No nonuniform reachability of these segments is used to infer strong local survival of a second branching walk.

**Priority scope.** The exact old affirmative results for unimodular base graphs are [Benjamini–Müller Lemma 3.6 and Corollary 3.8, PDF pp. 10–12](https://ems.press/content/serial-article-files/29618#page=10); the former is a positive-probability statement on arbitrary bases. Hutchcroft’s 2020 paper has the imported two-family strict nonintersection estimate and resolves different old questions about ends and SRW speed. Targeted searches did not locate the present uniform avoidance argument or the almost-sure strict assertion on arbitrary bounded-degree bases. Critical strictness is used twice, in (1)/(3) and to discard finitely many interfamily collisions.
