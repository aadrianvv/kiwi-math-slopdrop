# Ordinary hereditary WQO imposes no common sublinear clique-width rate

[Lozin–Razgon–Zamaraev, *Well-quasi-ordering versus clique-width*, §5 Question 3](https://wrap.warwick.ac.uk/id/eprint/93088/7/WRAP-well-quasi-ordering-versus-clique-width-Lozin-2017.pdf#page=15) asks for the maximal clique-width growth in hereditary induced-subgraph WQO classes, emphasizing a bound valid for all such classes. The [2018 JCTB paper](https://doi.org/10.1016/j.jctb.2017.09.012) proves ordinary WQO with unbounded clique-width by a ruler-word path-plus-cliques construction; their Theorem 2 gives a logarithmic upper bound in that class. We retain the factor/relabeling idea, but use expanding path-plus-matching cores and separate the growth of the active blocks from the growth of their spacer words.

**Theorem.** For every \(g:\mathbb N\to[1,\infty)\) with \(g(n)=o(n)\), there is an ordinarily induced-WQO hereditary class \(\mathcal A\) satisfying
\[
  \lim_{n\to\infty}\frac{\max\{\operatorname{rw}(G):G\in\mathcal A,\ |G|=n\}}{g(n)}
       =\infty,
  \qquad
  \max\{\operatorname{cw}(G):G\in\mathcal A,\ |G|=n\}=o(n).                 \tag{1}
\]
Thus there is no sublinear rate bounding clique-width on all such classes, even allowing the multiplicative constant to depend on the class, and the obstruction is at every sufficiently large size, not merely a subsequence. The trivial linear rate is optimal in this common-rate sense. We do not assert a single ordinary WQO class with a linear lower bound. This is separate from the [2026 Duron–Mählmann–Toruńczyk theorem](https://arxiv.org/abs/2607.10939) for 2-WQO, where clique-width is bounded.

## 1. A fixed expansion constant for a path plus a matching

For all sufficiently large even \(t\), the path with vertices \(1,\ldots,t\) admits a perfect matching \(M_t\) such that every cut \((S,S^c)\) with \(t/3\le |S|\le2t/3\) has at least \(\eta t\) crossing edges of the path or of the matching, for the fixed \(\eta=2^{-16}\). Choose the matching uniformly. For fixed balanced \(S\), expose its partners by picking one still-unmatched vertex of \(S\) each time for the first \(r=\lfloor t/12\rfloor\) steps. This is possible since at most \(2r\) vertices of \(S\) are used. At each step at least \(t/3-r\ge t/4\) vertices of \(S^c\) remain, so the conditional crossing probability is at least \(1/4\). Using independent uniforms for the conditional Bernoulli outcomes, the total dominates \(\operatorname{Bin}(r,1/4)\). For large \(t\), \(r\ge t/13\) and \(\eta t<r/8\); the usual binomial Chernoff bound gives probability at most \(\exp(-r/32)\le\exp(-t/416)\) of fewer than \(\eta t\) matching crossings.

Cuts with fewer than \(\eta t\) path crossings are specified by the initial side and the set of change edges, at most \(2(t+1)\exp(tH(\eta))\), where \(H(u)=-u\log u-(1-u)\log(1-u)\). Since \(H(\eta)\le\eta(1+\log(1/\eta))<1/1000\), the union bound tends to zero. This proves existence with constants independent of \(t\); fix one such matching for each even \(t\) past a constant \(t_*\).

## 2. The word construction and ordinary WQO

Associate a graph to a word by joining positions that are consecutive or have equal symbols. Start with a one-symbol word \(W_0\), and write \(m_i=|W_i|\), \(L_i=m_i+1\). At stage \(j\), choose an index \(k_j\le j\), with \(k_j\to\infty\), and an even \(t_j\ge t_*\). Put
\[
 U_j=W_{k_j}a_1W_{k_j}a_2\cdots a_{t_j}W_{k_j},
 \qquad
 W_{j+1}=W_j\,b_j\,U_j\,c_j\,W_j .                                   \tag{2}
\]
The two separators \(b_j,c_j\) are distinct fresh singletons, and the \(a_i\)'s use other fresh symbols with each equality pair exactly a matched pair of \(M_{t_j}\). New alphabets of distinct stages are disjoint. Neighboring symbols never coincide, by induction. Every \(W_s\) with \(s\ge i\) begins and ends with \(W_i\). Take the infinite prefix limit \(w\) and let \(\mathcal A\) be the age of its graph.

Two facts hold for each fixed \(i\). Choose \(J\ge i\) large enough that \(k_j\ge i\) for all \(j\ge J\). First, copies of \(W_i\) occur with uniformly bounded gaps in \(w\). The finitely many \(W_s\) with \(i\le s\le J\) each begin/end with \(W_i\), and have some common bound on gaps between starts of these copies. At every later splice in (2), the constituents are earlier \(W_s\)'s with \(s\ge i\), separated by just one fresh symbol. Thus the gap from the last boundary copy in one to the first in the next is \(L_i\). Induction gives a global bound on gaps, and hence a length such that every consecutive interval of at least that length contains \(W_i\).

Second, if *old* means a symbol introduced by \(W_J\), any two *high* positions (symbols not in \(W_J\)) are at distance at least \(L_i\). There are none before stage \(J\); in each later splice the new singleton symbols are separated by constituents of length at least \(m_i\), and all such constituents have a low \(W_i\)-buffer at both ends. This proves the claimed spacing inductively and then in the limit.

Take any infinite sequence of age members, and pick a realization by a finite position set for each. Call its maximal consecutive runs factors. If factor lengths are unbounded, a sufficiently long factor of a later graph contains some \(W_i\) containing any fixed earlier graph. Otherwise all factors have length at most a constant \(c\); choose \(L_i>c\) and use the old alphabet of \(W_J\) above. Each factor is one of finitely many exact words in the old alphabet with at most one wildcard standing for an actual high symbol. Record the count vector for old-only factor types. Group factors with a wildcard by their actual high symbol and record for each symbol the vector of its wildcard factor counts by type. The full code is a finite-dimensional natural-number vector together with a finite multiset of such vectors. Dickson's lemma and Higman's lemma for a list of multiset entries give a WQO under coordinatewise domination and injective domination of multisets, respectively. If one code is below another, align each factor in order with a distinct factor of identical type, using one global injective renaming of actual high symbols. Within factors all consecutive adjacencies and equalities are retained. Across distinct factors position differences are at least two in both words, so only same-symbol edges matter, and the global injection preserves these in both directions. Thus the matches give induced embeddings and the age is ordinarily WQO.

## 3. Old cliques cannot erase the cut ranks of the active blocks

For \(G[U_j]\) with its \(t=t_j\) terminals, let \(S_0\) be the same successor path with the fresh matching but no old-symbol cliques. Any cut balanced on the terminals has at least \(\eta t\) crossing edges in \(S_0\): matchings are unchanged and each crossing path edge of the core yields a distinct crossing edge along its subdivided successor path. In the degree-three graph \(S_0\), a bipartite cut with \(h\) edges contains an induced matching of size at least \(h/18\): greedily choose one edge and discard every cut edge incident to a neighbor of either endpoint on the corresponding opposite cut side, at most \(2\cdot3^2\) per step. Hence \(S_0\) has cut rank at least \(\eta t/18\) over \(\mathbb F_2\).

Let \(A\) and \(A_0\) be the binary cut matrices of \(G[U_j]\) and \(S_0\), and let \(q\) be the number of old symbols of \(W_{k_j}\) occurring on both sides. Since neighboring symbols differ and the fresh matching does not use any old symbol, the difference \(A-A_0\) is a sum of \(q\) rank-one matrices of old symbol cliques. To control this loss **independently of \(q\)**, take one row and one column for each of the \(q\) symbols. The diagonal is 1, while off-diagonal entries are exactly those of \(A_0\). The directed off-diagonal graph on the color indices has outdegree and indegree at most three. Its undirected version has maximum degree six, so an independent set of at least \(q/7\) indices yields an identity submatrix. It follows that \(q\le7\operatorname{rank}A\), and consequently
\[
       \eta t/18\le\operatorname{rank}A_0
         \le\operatorname{rank}A+q\le8\operatorname{rank}A .
\]
Every rank-decomposition has an edge balanced on the terminals: root at a subdivision of an edge, take a deepest node above weight \(2t/3\), and one of its at most two children has weight between \(t/3\) and \(2t/3\). Here each terminal leaf has weight one and the other leaves have weight zero. This gives
\[
                       \operatorname{rw}(G[U_j])\ge\eta t_j/144 .        \tag{3}
\]

## 4. Every large size and the individual sublinear upper bound

Set \(\rho(m)=\sup_{n\ge m}g(n)/n\), positive and tending to zero. At stage \(j\), take the largest \(k_j\le j\) with \(L_{k_j}\le\min(\sqrt{m_j},\rho(m_j)^{-1/2})\), or \(0\) if the choice set is empty. Since \(m_j\to\infty\), every fixed cutoff becomes admissible, so \(k_j\to\infty\) as required. Let \(t_j\) be the least even integer at least \(\max(t_*,m_j/L_{k_j})\). For all large \(j\), \(m_j/L_{k_j}\ge\sqrt{m_j}\) and
\[
                m_j\le |U_j|\le m_j+3L_{k_j}\le 2m_j,
       \qquad   3m_j\le m_{j+1}\le5m_j .
\]
For \(m_{j+1}\le n<m_{j+2}\), pad the selected block \(U_j\) with other positions of \(w\) to reach size \(n\). This preserves the induced subgraph and thus does not decrease rank-width (restrict the leaves of a rank-decomposition to see induced-subgraph monotonicity). By (3) and \(n\le25m_j\), its rank-width is at least \(\eta n/(3600L_{k_j})\). Dividing by \(g(n)\) gives at least \(\eta/[3600L_{k_j}\rho(m_j)]\ge \eta/[3600\sqrt{\rho(m_j)}]\to\infty\).

Finally fix \(i,J\) and the old alphabet of \(W_J\) from §2. In an induced \(n\)-vertex graph mark as *persistent* every high symbol appearing in a factor with at least two high positions. If such a factor contains \(l\) high positions, its length is at least \((l-1)L_i+1\), so its high count is at most twice its length divided by \(L_i\). The total number of persistent symbols is therefore at most \(2n/L_i\). Keep a separate construction label for each old or persistent symbol, \(K\le|\operatorname{alph}W_J|+2n/L_i\) labels in all. All other high symbols occur in factors with no second high position, and factors using the same such symbol are grouped together. Those groups have no connections to each other except through kept labels, and each group's unkept high positions form its own clique.

For completeness, build each factor sequentially with a label per kept symbol, one temporary symbol for the nonpersistent high group when present, and two extra labels for the last endpoint and new vertex. Joining the new vertex to the previous endpoint and all earlier vertices of its intended type creates exactly the consecutive and equal-symbol edges; release the previous endpoint to its intended type. To merge factors in one nonpersistent group, use two copies of the symbol labels and join equal corresponding labels across the parts before identifying copies. Then relabel the finished group's temporary symbol inert. Merge the remaining factors and all finished groups by the same two-copy scheme, now joining only corresponding kept labels and never inert labels. This costs at most \(2K+8\) labels. Thus for every fixed \(i\) the upper limit of \(\operatorname{cw}(G)/|G|\) along the age is at most \(4/L_i\). Since \(L_i\to\infty\) and \(\operatorname{rw}\le\operatorname{cw}\), this completes (1).

A targeted search found the original logarithmic power-graph family and the separate (now settled) 2-WQO conjecture, but no earlier proof of the common-rate conclusion.