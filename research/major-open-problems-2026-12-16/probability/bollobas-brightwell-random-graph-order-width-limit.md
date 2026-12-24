# The sparse random-graph-order width has a limiting constant

[Bollobás–Brightwell, *The width of random graph orders*, Mathematical Scientist 20 (1995), 69–90](https://www.researchgate.net/publication/266313431_The_width_of_random_graph_orders) study the order obtained by orienting \(G(n,p)\) from smaller to larger labels and taking transitive closure. The original article abstract explicitly leaves open whether the width coefficient \(C(p)\) converges as \(p\to0\) in the regime \(pn\to\infty\), \(p\log n\to0\). We prove that it does. The [author's bibliography](https://umwa.memphis.edu/fcv/viewcv.php?personUUID=bollobas) confirms the 1995 volume and pages. This is a width limit, not a dimension bound or a numerical evaluation of the new constant.

**Theorem.** Let \(W_{n,p}\) be the width of this random order. There is a deterministic \(0<C_*<\infty\) such that, if \(np_n\to\infty\) and \(p_n\log n\to0\), then
\[
 p_n W_{n,p_n}\longrightarrow C_*.
\]
Convergence holds in probability and, for any coupling of the graphs along such a sequence, almost surely. More precisely, for each fixed \(\eta>0\) there are \(T,c,C,p_0>0\) such that
\[
 \mathbb P\bigl(|p W_{n,p}-C_*|>\eta\bigr)
 \le Cn e^{-c/p}\qquad(0<p<p_0,\ n\ge T/p).                    \tag{1}
\]
One characterization is \(C_*=\sup_{t>0}w(t)\), where \(w(t)\) is a fixed-window matching limit described below.

## 1. Large antichains concentrate spatially after discarding their end fractions

The use of absent length-two paths in width bounds goes back to [Barak–Erdős (1984)](https://www.renyi.hu/~p_erdos/1984-14.pdf#page=3). Here the central gap sum turns this into a sparse-limit localization estimate.

Write \(q=1-p\). For a proposed antichain \(a_1<\cdots<a_k\), the \(\binom k2\) direct edges within it must be absent. At every outside vertex in the \(j\)-th gap, there cannot simultaneously be an edge from some \(a_i\) with \(i\le j\) and an edge to some \(a_i\) with \(i>j\), since that would produce a directed path of length two. For different outside vertices these tests use disjoint edges, also disjoint from the within-antichain edges. Thus, writing \(g_j=a_{j+1}-a_j-1\) and \(r_j=1-(1-q^j)(1-q^{k-j})\),
\[
 \mathbb P(a_1,\ldots,a_k\text{ is an antichain})
 \le q^{\binom{k}{2}}\prod_{j=1}^{k-1}r_j^{g_j}.               \tag{2}
\]
Summing over the initial position and all nonnegative gap vectors bounds the mean number of \(k\)-antichains by
\[
 n q^{\binom{k}{2}}\prod_{j=1}^{k-1}(1-r_j)^{-1}
 =n q^{\binom{k}{2}}\prod_{j=1}^{k-1}(1-q^j)^{-2}
 \le n q^{\binom{k}{2}} e^{\pi^2/(3p)}.                       \tag{3}
\]
Indeed, with \(\beta=-\log q\ge p\), expansion of the logarithm gives
\[
 -\sum_{j\ge1}\log(1-q^j)=\sum_{m\ge1}\frac{1}{m(e^{\beta m}-1)}
 \le \frac{\pi^2}{6p}.
\]
In particular a fixed sufficiently large \(a\) gives \(\mathbb P(W_{n,p}\ge\lceil a/p\rceil)\le n e^{-c/p}\) for small \(p\).

Here is the stronger localization statement we need. Fix \(a>0,\ 0<\delta<1/2\), let \(k=\lceil a/p\rceil\) and \(j_0=\lceil\delta k\rceil\). For sufficiently large fixed \(t_0=t_0(a,\delta)\) the probability that any \(k\)-antichain has
\[
 a_{k-j_0+1}-a_{j_0}>t_0/p
\]
is at most \(n e^{-c/p}\). To prove this, note \(r_j\le1-(1-e^{-\delta a})^2<1\) uniformly on \(j_0\le j\le k-j_0\). Choose \(\theta>0\) and a constant \(D\) with \(e^\theta r_j<1\) and \((1-e^\theta r_j)^{-1}\le D(1-r_j)^{-1}\) on this range. Its span is the sum of \(g_j+1\) on this range. Multiply the geometric gap sum of (2) by \(e^{\theta\sum g_j}\) on these gaps, and extract the factor \(e^{-\theta(t_0/p-k)}\) for the exceptional event. The tilted sum is at most \(n e^{-\theta(t_0/p-k)} D^{k} e^{\pi^2/(3p)}\) by (3). Taking \(t_0\) large proves the claim. The localized portion contains \(k-2j_0+2\ge(1-2\delta)k\) vertices. The outer gaps were summed with their original geometric weights; there is no union bound over arbitrary choices for their endpoints.

## 2. A fixed window: bounded-degree, bounded-path comparison for maximum matching

Fix \(t>0\) and put \(N=\lfloor t/p\rfloor\). For any finite poset on \([N]\), form the bipartite graph with two copies of \([N]\), containing edge \(x_{\rm left}y_{\rm right}\) for each strict comparison \(x<y\). If its maximum matching size is \(\nu\), Dilworth's theorem gives \(W=N-\nu\): a matching joins vertices into disjoint strictly increasing paths, producing \(N-\nu\) chains, and consecutive steps in a chain cover give the converse matching. Thus here the edges of the bipartite graph correspond to all directed reachabilities, not just original graph edges.

On the original random graph, call vertices of undirected degree \(>K\) high. Delete all their incident edges (retain the isolated vertices) and orient from smaller to larger. Form \(B_{K,L}\), the bipartite comparator graph defined just above but using only paths of lengths \(1,\ldots,L\) in this trimmed directed graph, and let \(\nu_{K,L}\) be its matching number. Call a source \(x\) bad if at least one of the following holds:
* In the original graph a directed path of length at most \(L\) from \(x\) ends at a high vertex, with all earlier vertices on the path low; length zero is allowed.
* In the trimmed graph a directed path of length \(L\) starts at \(x\).

Write \(D_{K,L}\) for the number of bad sources. Starting at a good \(x\), every original directed path is entirely low and has length less than \(L\): a path meeting a high vertex in its first \(L\) steps triggers the first test, and otherwise a path of length at least \(L\) triggers the second. Deleting the bad left clones therefore makes the full reachability comparator graph and \(B_{K,L}\) identical. Deleting \(D_{K,L}\) left vertices changes a matching number by at most \(D_{K,L}\), so
\[
 0\le \nu-\nu_{K,L}\le D_{K,L}.                              \tag{4}
\]

First choose \(L\) and then \(K\). The expected proportion triggering the second test is at most \(N^{-1}\binom{N}{L+1}p^L\le (Np)^L/(L+1)!\); each \((L+1)\)-subset has just one possible increasing path. This can be made arbitrarily small with fixed large \(L\), uniformly for small \(p\). For the first test ignore orientations and enumerate underlying simple paths of length \(\ell\le L\) from each source. Conditional on the specified edges of such a path, its final vertex has at most one already specified present incident edge, with the remaining incident edges independent Bernoulli; for length zero none is specified. The expected marked fraction is therefore bounded by
\[
 \left(\sum_{\ell=0}^L (Np)^\ell\right)
 \mathbb P\bigl(1+\operatorname{Bin}(N-1,p)>K\bigr).
\]
With \(t,L\) fixed this tends to zero uniformly in small \(p\) as \(K\to\infty\). Thus for any \(\epsilon>0\) we can choose fixed \(L,K\) with \(\mathbb E D_{K,L}\le\epsilon N\).

Both \(D_{K,L}\) and \(\nu_{K,L}\) have a deterministic one-edge Lipschitz bound depending only on \(K,L\). For the first bad-source test, a status change needs a witnessing path in one of the two graphs which either uses the flipped edge or contains one of its endpoints whose low/high status changes. On a witnessing path all internal vertices are low. Thus if the first affected vertex is low, any affected source lies within backward low-path distance at most \(L\) of one of the two endpoints, giving at most \(1+K+\cdots+K^L\) possible sources per endpoint in that graph. If the high terminal itself changed status, its degree is exactly \(K+1\) on the high side, so its possible first backward step costs at most \(K+1\) rather than an unbounded high degree. This includes length zero. For the other test and the comparator, the trimmed graphs differ in at most \(2(K+1)+1\) edges: a vertex crosses the degree threshold only near degree \(K\). Each trimmed graph has degree at most \(K\). Any newly present or lost short path must contain a modified edge in its witnessing graph, and its starting vertex lies within backward distance \(L\) of the modified edge's tail there. Hence only a bounded number of starting vertices can change. In particular only that many left rows of the bipartite comparator can change, which proves the Lipschitz bound for its matching number. Count both witnessing graphs in these bounds.

For either functional \(X\) with this Lipschitz constant \(A\), expose the \(\binom N2\) independent Bernoulli edges one at a time. Its Doob increment has the form \((\xi_i-p)\Delta_i\) with \(|\Delta_i|\le A\), since the conditional expectations for the two choices of the edge couple using identical future edges. The predictable variance sum is at most \(p(1-p)\binom N2 A^2=O(N)\) for fixed \(t,K,L\), and each increment is bounded by \(A\). [Freedman's martingale inequality](https://doi.org/10.1214/aop/1176996452) therefore gives, for fixed \(\epsilon>0\),
\[
 \mathbb P(|X-\mathbb E X|>\epsilon N)\le 2e^{-c_{\epsilon,t,K,L}N}.     \tag{5}
\]
Ordinary bounded differences over \(N^2\) edges would not supply this scale.

## 3. Fixed-window local convergence and an exponential error bound

For fixed \(t,K,L\) the random bipartite graphs \(B_{K,L}\) have bounded degree and a deterministic Benjamini–Schramm limit in probability. To see the underlying marked limit, sample a uniformly rooted \(G(N,p)\) with \(Np\to t\), attaching its integer label divided by \(N\) as time mark. Equivalently assign a uniform independent label permutation before orienting the graph, since the Erdős–Rényi law is invariant under relabeling. Exploration to any fixed radius converges to a Poisson(\(t\)) Galton–Watson tree with independent uniform \([0,1]\) marks: for a fixed finite exploration the binomial offspring converge to Poisson and collisions vanish, and the sampled labels are uniform without replacement; truncating the exploration makes its size bounded, with the truncation probability tending to zero. Two uniformly sampled roots have asymptotically independent such finite explorations, so the empirical rooted laws converge in probability. Direct edges by increasing marks (no ties in the limit), apply the degree cutoff, and construct the short-reachability bipartite double with uniform choice of root clone. This is local: a radius-\(r\) ball of the double is determined by the marked original radius-\(((r+1)L+1)\) ball, the extra radius determining the degree cutoff. This proves the claimed limit for \(B_{K,L}\).

By [Bordenave–Lelarge–Salez, *Matchings on infinite graphs*, Theorem 11](https://arxiv.org/pdf/1102.0712#page=13), equivalently the bounded-degree matching-continuity result of Elek–Lippner, \(\nu_{K,L}/N\) has a deterministic limit in probability and in expectation. Applying the stated deterministic-sequence theorem to almost surely locally convergent subsubsequences proves this version in probability. Inequality (4) and the arbitrarily small \(\mathbb E D_{K,L}/N\) show by a liminf–limsup squeeze that \(\mathbb E\nu/N\) also has a deterministic limit. Define
\[
 w(t)=\lim_{p\downarrow0}p\,\mathbb E W_{\lfloor t/p\rfloor,p}.
\]
The same argument gives the fixed-window concentration
\[
 \mathbb P\bigl(|pW_{\lfloor t/p\rfloor,p}-w(t)|>\eta\bigr)
 \le C_{t,\eta}e^{-c_{t,\eta}/p}\qquad(p\text{ small}).        \tag{6}
\]
Indeed choose the fixed \(L,K\) so (4) has expectation at most \(\epsilon N\), for \(\epsilon\) much smaller than \(\eta/(1+t)\), then use (5) for both \(D_{K,L}\) and \(\nu_{K,L}\) and the respective expectation limits. The factors \(pN\to t\) are fixed-scale harmless. All windows of this size have the same law whenever contiguous: a directed path between two of their labels cannot leave the window.

One can also express \(w(t)\) from the bounded-degree rooted limit in this proof: by the same matching theorem it is \(t\) times the infimum over integer \(K,L\) of the mean zero-temperature root exposure in the corresponding directed-reachability double of the time-marked Poisson(\(t\)) tree. This follows from (4) and the fact truncation only decreases the matching number, with \(2N\) clones in total. The limit need not itself be a tree after this local transformation, and no tree-only matching formula is invoked.

## 4. Remove the window restriction

The function \(w(t)\) is nondecreasing by contiguous restriction. It is finite and uniformly bounded in \(t\) by (3) and (6), and it is positive for some \(t>0\): even vertices isolated in the original window graph give a mean fraction tending to \(e^{-t}\), so \(w(t)\ge t e^{-t}\). Thus \(C_*=\sup_t w(t)\in(0,\infty)\).

For the lower tail choose a fixed \(t_-\) with \(w(t_-)>C_*-\eta/2\); a single window and (6) suffice whenever \(n\ge t_-/p\). For the upper tail, if \(W_{n,p}>(C_*+\eta)/p\), take an antichain of \(k=\lceil(C_*+\eta)/p\rceil\) vertices. Fix \(\delta>0\) sufficiently small that \((1-2\delta)(C_*+\eta)>C_*+\eta/2\). Section 1 shows, except on probability \(n e^{-c/p}\), that its central portion lies in a fixed-size window of at most \(\lfloor t_+/p\rfloor\) vertices for a sufficiently large fixed \(t_+\); enlarge an interval by one unit in \(t_+\) to absorb rounding. Choose a full window of that size containing it (for \(n\ge t_+/p\)). The window then has normalized width \(>C_*+\eta/2\). There are at most \(n\) such windows; by (6) and \(w(t_+)\le C_*\) their union has probability at most \(C n e^{-c/p}\). This proves (1). Along the stipulated joint regime its right side is summable in \(n\) for each fixed \(\eta\). This proves the almost-sure and probability conclusions and answers the original limit question.

**Priority scope.** The 1995 authors already prove the scale \(1/p\) and establish bounds \(1.455<C(p)<2.428\); only convergence of the coefficient (and (1) and the fixed-window characterization) is asserted here. Their [1997 structural paper](https://doi.org/10.1137/S0895480194281215) studies posts and normal laws for other statistics, while [Gao–Kumar, arXiv:2504.19029v2](https://arxiv.org/abs/2504.19029) concerns dimension, citing the 1995 width result. A search of these and follow-up work did not locate an earlier proof of the particular width limit. No explicit numerical value of \(C_*\) is asserted.
