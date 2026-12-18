# Dependent comparison arrays: sharp volume on arbitrary observation graphs

[Vuksanović–Hildebrand, *On cyclic and nontransitive probabilities*, §6, pp. 20–21](https://arxiv.org/pdf/2012.05198#page=20) discuss all pairwise comparison probabilities and also explicitly propose allowing dependence. Without independence, full arrays form the classical linear-ordering polytope \(P_n\subset[0,1]^N\), \(N=\binom n2\). Its leading log-volume coefficient is half the independent one:
\[
 \log |P_n|=-\tfrac12 N\log n+O(N),\qquad
 \log |K_n|=-N\log n+O(N)\quad\text{in the independent model}.
\tag{1}
\]

More generally, for a finite simple graph \(G=(V,E)\) with \(m>0\) edges, let \(P_G\subset[0,1]^E\) be the projection of the linear-ordering polytope onto the observed edges. For an orientation \(\mathcal O\), write \(d_i(\mathcal O)\) for the outdegree of vertex \(i\). Put \(0\log0=0\) and define the orientation cost
\[
 H(G)=\min_{\mathcal O}\sum_i d_i(\mathcal O)\log d_i(\mathcal O).
\]
Then, with absolute constants in the \(O(m)\),
\[
 \boxed{\quad\log|P_G|=-\tfrac12H(G)+O(m).\quad}
\tag{2}
\]
Equivalently the volume to the power \(1/m\) is within absolute constant factors of \(\exp[-H(G)/(2m)]\), for **every** observation graph, including irregular ones. An orientation attaining the minimum gives both bounds. No exact \(O(m)\) coefficient or finite-\(n\) exact volume is claimed.

## 1. Model and the deterministic weighted lower bound

Fix one indexing direction for each edge. For any jointly distributed real vector without pair ties, its random ranking is a total order almost surely, so its edge probabilities are a convex combination of the \(0/1\) order vectors. Conversely any distribution on the finitely many total orders can be realized by setting the real values to their ranks in a sampled order. This is the classical polytope model (cf. [Suck (1992)](https://doi.org/10.1016/0165-4896(92)90039-8)); the distinct independent-array proof is not invoked below.

Given weights \(w\in\mathbb R^E\), extend them to skew-symmetric \(w_{ij}=-w_{ji}\) on \(V\) and put zero on nonedges. In the indexed coordinate \(ij\), the order vector is 1 if \(i\prec j\), 0 otherwise. The score \(\sum_{i\prec j}w_{ij}\) is therefore twice the linear functional with weights \(w\) on the centered order vector. Write \(L_i=\sum_jw_{ij}\). We claim
\[
 \max_{\prec}\sum_{i\prec j}w_{ij}\ \ge\
 c_0\sum_i\Big(\sum_j w_{ij}^2\Big)^{1/2}.
\tag{3}
\]
Choose a random subset \(B\) by independent fair inclusion of every vertex and let \(A=V\setminus B\). Put each \(i\in A\) before or after \(B\), according to a sign \(s_i=1\) or \(-1\). Choose the order within each of the three groups uniformly. Internal \(B\) edges have mean score zero. An \(A\)-\(B\) edge from \(i\in A\) contributes \(s_iw_{ij}\); an internal \(A\) edge has expected score \(w_{ij}(s_i-s_j)/2\) in the indexing direction \(ij\). So the conditional mean total score is
\[
 \sum_{i\in A}s_i\left(\sum_{j\in B}w_{ij}+\tfrac12\sum_{j\in A}w_{ij}\right).
\]
Choose signs to take absolute values. Conditional on \(i\in A\), the corresponding expression inside the absolute value is \(\tfrac34 L_i+\tfrac14\sum_{j\ne i}\varepsilon_jw_{ij}\), with independent fair signs \(\varepsilon_j\). Symmetry gives \(\mathbb E|b+Z|\ge\mathbb E|Z|\) for symmetric \(Z\). The lower Khintchine bound (also from \((\mathbb EZ^2)^{3/2}/(\mathbb EZ^4)^{1/2}\le\mathbb E|Z|\) and the Rademacher fourth moment) gives (3) after averaging \(B\). This is a weighted analogue of the optimal-ranking excess in [Spencer (1971)](https://doi.org/10.1002/net.3230010204).

Fix any orientation, used only to **assign** each indexed edge to its tail, independently of the indexing directions. Cauchy–Schwarz at each tail gives
\[
 \sum_i\Big(\sum_jw_{ij}^2\Big)^{1/2}
 \ \ge\ \sum_{i:d_i>0}\frac1{\sqrt{d_i}}\sum_{e:\operatorname{tail}(e)=i}|w_e|.
\]
Since the centered polytope's support function is half the score maximum, it contains the centered rectangular box of side \(c_0/\sqrt{d_{\operatorname{tail}(e)}}\) in each coordinate \(e\). Its volume is \(c_0^m \exp[-\sum_i d_i\log d_i/2]\). Taking a minimizing orientation proves the lower bound in (2), and also shows full dimension.

## 2. The forest shattering estimate

Let \(\mathcal S_G\subset\{-1,1\}^E\) be the edge signs induced by total orders. A set \(F\subset E\) is shattered by \(\mathcal S_G\) exactly when it is a forest. Every orientation of a forest is acyclic and can be extended to a total order. If \(F\) contains a cycle, the orientation consistent with going around this cycle cannot be extended. Thus the VC dimension is exactly \(r=|V|-\#\mathrm{components}(G)\), the largest size of a spanning forest.

Let \(g\) be standard Gaussian in \(\mathbb R^m\). For \(0<\epsilon\le1\), [Haussler's packing theorem (1995), Theorem 1](https://www.cs.columbia.edu/~djhsu/coms4995-s20/haussler-packing.pdf#page=2), applied at scale \(\epsilon^2\) in normalized Hamming distance, gives a Euclidean \(2\epsilon\sqrt m\)-net of \(\mathcal S_G\) with log-cardinality \(O(r\log(C_1/\epsilon))\). At scales below a single sign difference the full sign set is such a net and the same packing bound at the minimum nonzero Hamming distance suffices. It follows that
\[
 \mathbb E\max_{s\in\mathcal S_G}\langle g,s\rangle \le C_2\sqrt{mr}.
\]
Indeed, choose such nets at \(\epsilon=2^{-j}\), and for every \(s\) choose successive closest net points, starting with one point at scale 1. The \(j\)-th increment is a centered Gaussian with standard deviation \(O(2^{-j}\sqrt m)\), among at most \(\exp(O(r(j+1)))\) pairs. The expected maximum absolute increment is at most \(O(2^{-j}\sqrt{mr(j+1)})\) by the Gaussian exponential-moment bound. Sum over \(j\); the finite sign set is exactly reached at fine scales.

The mean spherical support of \(P_G-\mathbf1/2\) is half the displayed Gaussian expectation divided by \(\mathbb E\|g\|\asymp\sqrt m\), so it is \(O(\sqrt r)\). Urysohn's inequality, and the \(m\)-th root of the volume of a unit Euclidean \(m\)-ball being \(O(1/\sqrt m)\), give the uniform bound
\[
 |P_G|^{1/m}\le C_3\sqrt{r/m}.
\tag{4}
\]

## 3. Sharp upper bound by the orientation of minimum cost

Fix an orientation attaining \(H(G)\), and write \(d_i\) for its outdegrees. If an oriented edge \(i\to j\) had \(d_i\ge d_j+2\), reversing just that edge would strictly reduce \(\sum_i d_i\log d_i\), by strictly increasing successive increments of \(x\log x\) on the nonnegative integers. Therefore every oriented edge satisfies \(d_j\ge d_i-1\).

Split the edges into levels \(E_\ell\), \(\ell\ge0\), by \(2^\ell\le d_{\operatorname{tail}(e)}<2^{\ell+1}\). Let \(m_\ell=|E_\ell|\) and \(G_\ell=(V,E_\ell)\). At most \(2^{-f}m_f\) vertices have \(2^f\le d_i<2^{f+1}\), since every outgoing edge of each of those vertices is in \(E_f\). For \(\ell\ge1\) every endpoint of \(E_\ell\) has degree \(d_i\ge2^\ell-1\ge2^{\ell-1}\). At level zero there can also be degree-zero heads, but there are at most \(m_0\) such vertices. Thus if \(r_\ell\) is the forest rank of \(G_\ell\), then \(2^\ell r_\ell\le S_\ell\), where
\[
 S_\ell=\sum_{f\ge\max(0,\ell-1)} 2^{\ell-f}m_f+\mathbf1_{\ell=0}m_0,\qquad
 \sum_{\ell\ge0}S_\ell\le5m.
\tag{5}
\]
The last bound is just the sum of a geometric series, first over \(\ell\le f+1\) for fixed \(f\).

The coordinate projection of \(P_G\) onto \(E_\ell\) is exactly \(P_{G_\ell}\). In disjoint coordinate blocks \(P_G\subset\prod_{\ell:m_\ell>0} P_{G_\ell}\). Apply (4) on each block to obtain
\[
 |P_G|\le C_3^m\,
 2^{-\frac12\sum_\ell\ell m_\ell}
 \prod_{\ell:m_\ell>0}(S_\ell/m_\ell)^{m_\ell/2}.
\]
Jensen's inequality with weights \(m_\ell/m\) bounds the log of the last factor by \((m/2)\log 5\) using (5). Finally \(H(G)=\sum_e\log d_{\operatorname{tail}(e)}\) lies between \((\log2)\sum_\ell\ell m_\ell\) and that quantity plus \(m\log2\). This proves the other half of (2).

For comparison with the global density parameters, let \(k\) be the least possible maximum outdegree. Then \(H(G)\le m\log k\); and Jensen on the at most \(2r\) nonisolated vertices shows \(H(G)\ge m\log(m/(2r))\). Here \(k=\lceil\max_{\emptyset\ne U\subseteq V}|E(U)|/|U|\rceil\) by Hall's theorem: assign each edge to one of \(k\) copies of either endpoint. Thus the earlier coarse bounds \(c/\sqrt k\le |P_G|^{1/m}\le C\sqrt{r/m}\) also follow. In a complete graph the global mean outdegree is \((n-1)/2\) and \(k\le\lceil n/2\rceil\); it follows that \(H(K_n)=N\log n+O(N)\), proving (1). The entropy form (2) does not require comparability of \(k\) and \(m/r\).

## 4. Position relative to prior work

The Gaussian estimate is related to classical unweighted tournament ranking estimates, including [Fernández de la Vega (1983)](https://doi.org/10.1016/0095-8956(83)90060-6); those are optimized scores in random tournaments rather than volumes. [Bruns (2022), §5.1.1](https://doi.org/10.1007/s40863-022-00317-9) computed volumes for \(P_n\) through \(n=7\). For complete bipartite observation graphs the object is the classical [biorder polytope projection, Doignon–Fiorini–Joret (2006), Proposition 5](https://doi.org/10.1016/j.jmp.2006.01.001).

Choosing an orientation to minimize the convex outdegree cost is related to [Borradaile et al., *Egalitarian graph orientations* (2017)](https://doi.org/10.7155/jgaa.00435). The optimization is equivalent to maximizing the Shannon entropy of the normalized outdegree vector, not minimizing it. That orientation literature is distinct from the volume estimate (2).

The full-dimensional edge-incidence polytope is not the [graphical zonotope](https://doi.org/10.1007/s00454-023-00586-x), or Zaslavsky's acyclotope of net degree vectors. The incidence map, with columns \(e_i-e_j\) in the chosen indexing directions, maps the centered \(P_G\) onto the graphical zonotope \(\sum_{ij\in E}[-(e_i-e_j)/2,(e_i-e_j)/2]\): each functional on vertex coordinates is maximized by comparing sorted vertex values, attaining the corresponding Minkowski-sum support bound. The image has dimension \(r\), while (2) concerns the \(m\)-dimensional edge polytope. We did not find the volume laws (1)–(2) for that edge polytope in the targeted literature.