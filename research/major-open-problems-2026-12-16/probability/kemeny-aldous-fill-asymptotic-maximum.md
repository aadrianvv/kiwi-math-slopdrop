# The asymptotic maximum Kemeny constant: Aldous–Fill Open Problem 6.13(a)

Research proof, 17 December 2026. The proof has been independently checked.

**Theorem.** For simple connected graphs on \(n\ge2\) vertices and simple random walk, let \(K(G)\) be the mean time to a target sampled from the stationary distribution, independent of the starting vertex. Then
\[
 \max_{|V(G)|=n}K(G)=\frac{n^3}{54}+O(n^{5/2}).
\]
In particular the asymptotic conjecture for \(\tau_0\) in Aldous–Fill Open Problem 6.13 is true. This is the first of the two asymptotics in that problem, not the relaxation-time statement already solved in 2018. It does not assert which graph is exactly maximal at each finite \(n\).

## 1. Electrical identity and degree clustering

For a connected simple graph let \(m\) be its edge count, \(d_x\) its degrees, and \(R_{xy}\) effective resistance in the network with unit conductance on every edge. The stationary mass is \(\pi_x=d_x/(2m)\). The random-target identity and the commute-time formula give
\[
 K(G)=\sum_{x,y}\pi_x\pi_y\mathbb E_x T_y
     =\frac1{2m}\sum_{\{x,y\}}d_xd_y R_{xy},
 \tag{1}
\]
where the sum on the right runs over unordered distinct pairs. Also \(R_{xy}\le\operatorname{dist}_G(x,y)\) by sending a unit flow along a shortest path.

Fix a threshold \(h\ge1\). Call a vertex heavy if \(d_x\ge h\); all others are light. Cluster the heavy vertices by joining two of them whenever their closed graph neighborhoods intersect, taking connected components in this overlap graph. For every component \(U\) let \(C_U=\bigcup_{x\in U}N[x]\), include every vertex of this union in the cluster, and let \(s=\sum_U |C_U|\). Clusters are pairwise disjoint; intersecting unions would give an overlap edge between their underlying components. Every cluster induces a connected subgraph. Every neighbor of each heavy vertex in \(C_U\) lies in \(C_U\), and every heavy vertex belongs to exactly one cluster. Thus with \(W_U=\sum_{x\in U}d_x\),
\[
 W_U\le |C_U|(|C_U|-1)\le |C_U|^2. \tag{2}
\]
If there are \(k\) clusters, then \(k\le s/h\).

We will also use the sum-of-diameters bound
\[
 \sum_U\operatorname{diam}(G[C_U])\le4s/h. \tag{3}
\]
Indeed, for two vertices in \(C_U\) choose respective heavy centers whose closed neighborhoods contain them, and a shortest overlap path of \(L\) edges between these two centers. Nonconsecutive centers cannot be adjacent in the overlap graph, so every other neighborhood along this path is pairwise disjoint. Their number is at least \((L+1)/2\) and each has at least \(h\) vertices inside \(C_U\). Each overlap edge gives a walk of length at most two inside the union, with two more steps sufficient at the endpoints. Therefore the distance inside \(G[C_U]\) is at most \(2L+2\le4|C_U|/h\).

## 2. Quotient tree bound

Contract each cluster to one vertex and keep every other vertex unchanged. Discard loops and choose any spanning tree of the connected quotient. The tree has \(n-s+k-1\) edges, and we give each cluster vertex mass \(W_U\), all other vertices zero. For heavy \(x\in U\), \(y\in V\), a quotient tree path from \(U\) to \(V\) lifts to a walk from \(x\) to \(y\) along one representative edge per tree edge, plus routes inside each cluster encountered. It encounters each quotient vertex at most once and accordingly, by (3),
\[
 R_{xy}\le d_{\mathrm{tree}}(U,V)+4s/h .
\]
This covers pairs within one cluster as well, by interpreting the tree distance as zero. In (1), pairs with a light endpoint contribute at most \(n\sum_{\mathrm{light}\ x}d_x\le n^2h\), using \(R_{xy}\le n-1\), summing the other endpoint's degree and dividing by \(2m\). The error from replacing each heavy pair's resistance by the quotient-tree distance is at most \((4s/h)m\le2n^3/h\), since \(\sum_{\{x,y\}}d_xd_y/(2m)\le m\).

The weighted sum of tree distances equals the sum over tree edges of the product of the masses on its two sides. For an edge cutting the cluster sizes into total \(a,b\) on the two sides (\(a+b=s\)), write \(W_L,W_R\) for the corresponding masses. By (2), \(W_L\le a^2\), \(W_R\le b^2\). Also \(W_L+W_R\le2m\). Thus every edge contributes to our bound for (1) at most
\[
 \frac{W_LW_R}{2m}\le
 \frac{W_LW_R}{W_L+W_R}\le\frac{a^2b^2}{a^2+b^2}
 \le\frac{(a+b)^2}{8}=\frac{s^2}{8}.
\]
The term is zero if either side has zero mass. The middle comparison uses monotonicity in each nonnegative mass. For the last inequality, with \(a+b\) fixed, \(a^2b^2/(a^2+b^2)=(ab)^2/((a+b)^2-2ab)\) increases in \(ab\) and is maximized at \(a=b\).

Combining the tree-edge count, \(k\le s/h\), and the two errors gives
\[
 K(G)\le \frac{(n-s)s^2}{8}+n^2h+\frac{17n^3}{8h}
 \le \frac{n^3}{54}+n^2h+\frac{17n^3}{8h}.
\]
Here \((n-s)s^2/8\) on \(0\le s\le n\) has unique maximum \(n^3/54\) at \(s=2n/3\). Choosing \(h=\sqrt n\) proves the stated upper bound.

## 3. Lower bound and exact scope

Take two disjoint cliques of size \(p=\lfloor n/3\rfloor\) and join one vertex of each with a path having \(r=n-2p\) internal vertices. Every cross-clique unit current must traverse all \(r+1\) bridge edges of the joining path, so every cross-clique resistance is at least \(r+1\). Each clique has total degree \(p(p-1)+1\). Thus the cross-clique terms in (1) alone give
\[
 K(G)\ge (r+1)\frac{(p(p-1)+1)^2}{2p(p-1)+2(r+1)}
        =\frac{n^3}{54}-O(n^2).
\]
This is the classical barbell lower bound, reproduced here in its simple electrical form.

**References and priority.** The exact \(\tau_0\) conjecture is [Aldous–Fill, Chapter 6, Open Problem 6.13, p. 216](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=216); the chapter dates to October 1994, and the same displayed conjecture appears in the original [Chapter 6 draft](https://www.stat.berkeley.edu/users/aldous/RWG/Chap6.pdf#page=10). Their continuous- and discrete-time conventions give the same mean for the rate-one embedding. [Aksoy–Chung–Tobin–Tait (2018), Theorem 4](https://sinanaksoy.com/publication/aksoy-2018/aksoy-2018.pdf#page=4) settles the relaxation-time conjecture only. [Breen et al. (2019), *Computing Kemeny's constant for a barbell graph*](https://journals.uwyo.edu/index.php/ela/article/download/5175/4941/5239#page=4) computes the Kemeny constant on the candidate family, not the all-graph asymptotic upper bound. [Kirkland, *Kemeny's constant and the Kirchhoff index for the cluster of highly symmetric graphs* (2021)](https://www.sciencedirect.com/science/article/pii/S0096300321003726) discusses the unresolved maximization and classical lower bound. The stronger exact maximizing-graph question remains conjectural in [Hu et al., *Extremal polygonal chains with respect to the Kemeny's constant* (2026)](https://www.sciencedirect.com/science/article/abs/pii/S0166218X26004816). Targeted searches for the all-graph asymptotic upper bound (including alternate Kemeny/random-target nomenclature and AI research repositories) did not locate it; the new assertion here is just that sharp leading constant with a quantitative upper error, not exact maximizers.