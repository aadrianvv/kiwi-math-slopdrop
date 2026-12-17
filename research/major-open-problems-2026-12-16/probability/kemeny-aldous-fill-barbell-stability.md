# Asymptotic barbell stability for the maximum Kemeny constant

Independently checked companion to the [proof](kemeny-aldous-fill-asymptotic-maximum.md) of Aldous–Fill Open Problem 6.13 for \(\tau_0\). The statement is asymptotic; it does not identify a finite-\(n\) exact maximizer.

**Theorem.** For a sequence of simple connected graphs \(G=G_n\) on \(n\to\infty\) vertices, the following are equivalent.

1. \(K(G)=(1/54+o(1))n^3\).
2. There are disjoint vertex sets \(C_1,C_2\) with \(|C_i|=(1/3+o(1))n\), whose induced subgraphs are missing only \(o(n^2)\) edges from the respective cliques, and with \(\operatorname{dist}_G(C_1,C_2)=(1/3+o(1))n\).

Such graphs have a shortest connecting path through all but \(o(n)\) remaining vertices. After deleting those \(o(n)\) other vertices, adding the missing clique edges, and deleting at most \(O(n)\) extraneous attachment edges, the resulting graph is a barbell with both clique sizes and joining-path length \((1/3+o(1))n\). The distance condition in (2) is material: edit closeness alone does not rule out a shortcut.

## Necessity

Use the degree clustering and quotient spanning tree from the main theorem with \(h=\sqrt n\). Write \(s\) for the total cluster size, \(k=O(\sqrt n)\) for their number, \(W_U\) for their heavy degrees, and \(m=|E(G)|\). The main theorem proved
\[
 K(G)\le \sum_{e\in E(\mathrm{tree})}\frac{W_L(e)W_R(e)}{2m}+O(n^{5/2})
 \le \frac{(n-s)s^2}{8}+O(n^{5/2}).
\]
Since \(x\mapsto(1-x)x^2/8\) on \([0,1]\) has the unique maximum \(1/54\) at \(x=2/3\), assumption (1) forces \(s/n\to2/3\). The quotient tree has \(n-s+k-1=(1/3+o(1))n\) edges. Some edge therefore has \(W_LW_R/(2m)\ge(1/18-o(1))n^2\), by the first displayed inequality and averaging. Its upper bound \(s^2/8=(1/18+o(1))n^2\) shows this edge is asymptotically saturated.

Write \(a,b\) for the total cluster sizes on its two sides, \(a+b=s\). Equality in \(a^2b^2/(a^2+b^2)\le s^2/8\) on the normalized compact domain is possible only at \(a=b\); hence \(a,b=(1/3+o(1))n\). Equality in the remaining bounds \(W_LW_R/(2m)\le W_LW_R/(W_L+W_R)\le a^2b^2/(a^2+b^2)\) at this positive limiting point requires \(W_L=a^2,\ W_R=b^2,\ 2m=W_L+W_R\), because \(UV/(U+V)\) strictly increases in each coordinate for \(U,V>0\). Applying this argument to normalized subsequential limits gives
\[
 W_L=(1/9+o(1))n^2,\quad W_R=(1/9+o(1))n^2,\quad 2m=(2/9+o(1))n^2 .
\]
On each side, the inequalities
\[
 W_L\le\sum_{U\text{ on left}}|C_U|^2
       \le \left(\max_{U\text{ on left}}|C_U|\right)a\le a^2
\]
and their right counterparts yield a largest cluster \(C_1,C_2\) of sizes \(a-o(n), b-o(n)\), respectively. The other clusters' total size is \(o(n)\), so their total heavy degrees are \(o(n^2)\). Each of the two largest clusters therefore has heavy degree mass \((1/9+o(1))n^2\). All neighbors of those heavy vertices stay in their own cluster, which shows that each induced subgraph has at least half the respective mass in edges. Thus each is an almost-clique.

Light vertices have aggregate degree \(O(n^{3/2})\), and the smaller clusters aggregate heavy degree \(o(n^2)\). All resistance terms involving such vertices contribute \(o(n^3)\) by the bound \(R_{xy}<n\) and identity (1) of the main proof. Same-cluster resistance contributions are also \(o(n^3)\) because the two main cluster diameters are \(O(\sqrt n)\). Let \(D=\operatorname{dist}_G(C_1,C_2)\). Every cross-cluster resistance is at most \(D+O(\sqrt n)\), by joining two internal routes to a shortest set-to-set path. Their contribution is at most \((1/18+o(1))n^2(D+O(\sqrt n))\), since the ratio of the product of their heavy degree masses to \(2m\) was determined above. Thus (1) forces \(D\ge(1/3-o(1))n\). Since the internal vertices of a shortest set-to-set path avoid both clusters, \(D-1\le n-|C_1|-|C_2|=(1/3+o(1))n\). This proves (2).

## Sufficiency and the corridor structure

Under (2), take an actual shortest path \(p_0,\dots,p_D\) from \(C_1\) to \(C_2\). Its internal vertices are outside both sets and use all but \(o(n)\) other vertices. Let \(E\) consist of those exceptional vertices. The path is chordless, and each set \(C_i\) can be adjacent only to the internal path vertex next to it, since another edge between that set and the path would shorten the set-to-set distance.

For each nonempty connected component \(U\) of \(G[E]\), assign to its attachments outside \(E\) their path indices, treating all of \(C_1\) as index 0 and all of \(C_2\) as index \(D\). The span between the smallest and largest such indices is at most \(|U|+1\): two attachment vertices can be joined through \(U\) in at most \(|U|+1\) steps, so any larger span admits a shortcut from \(C_1\) to \(C_2\). This includes \(C_i\) attachments not equal to \(p_0,p_D\), because the shortest distance is between the entire sets. Summing these spans covers at most \(2|E|=o(n)\) path edges. Every internal path edge not covered by a span, apart from the first and last edges, is a bridge separating \(C_1,C_2\): assign each component of \(E\) to its unique attachment side, and use that no other path or clique edge can cross this cut. Thus any cross-cluster unit current must traverse at least \(D-o(n)\) distinct unit-resistance bridges, and every cross-cluster resistance is at least \(D-o(n)\).

Each clique has degree mass \((1/9+o(1))n^2\), and the total degree sum is \((2/9+o(1))n^2\), because the path and its remaining endpoint attachments have only \(O(n)\) edges, edges involving \(E\) number at most \(n|E|=o(n^2)\), and there is no edge between the cliques. The lower bound on cross resistance and the commute identity give \(K(G)\ge(1/54-o(1))n^3\). The all-graph upper bound supplies the reverse asymptotic.

Finally, after deleting \(E\), only the induced almost-cliques and corridor path with the described endpoint attachments remain. Filling in each clique and retaining only one edge in each attachment yields the claimed barbell by the stated edits.

**Relation to prior work.** This is an asymptotic structural strengthening of the old conjecture in Aldous–Fill Problem 6.13 for Kemeny's constant, not the stronger exact maximizing-graph conjecture discussed e.g. in [Hu et al. (2026)](https://www.sciencedirect.com/science/article/abs/pii/S0166218X26004816). No prior necessary-and-sufficient asymptotic stability result was found in the initial comparison with graph Kemeny/barbell work; the proof uses the elementary cluster-tree bound of the companion manuscript.