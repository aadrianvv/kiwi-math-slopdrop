# Universal independent extensions for Sullivan's second-neighborhood conjecture

17 December 2026. A pseudorandom oriented graph is a universal core for Sullivan's conjecture: one may add arbitrarily many independent vertices with completely adversarial incidence and orientation. In particular, asymptotically almost every tournament works simultaneously for every split extension, not just for random extensions or extensions of regular/almost-regular tournaments. The core may itself be noncomplete, and the theorem also applies at decreasing random edge density.

## 1. Deterministic criterion

All graphs are finite, loopless and have at most one directed arc per unordered pair. Use \(N^+_2(v)\) for directed distance **exactly** two, excluding immediate out-neighbors. Sullivan's 2006 Compromise Conjecture is \(|N^+_2(v)|\ge |N^-(v)|\) at some vertex, not the Seymour comparison with out-degree.

Let \(H\) be an \(n\)-vertex oriented graph on \(Y\), and let \(\delta=\min_{y\in Y}d_H^+(y)\) and \(b=n^{-1}\sum_{y\in Y}\ell_y\), where \(\ell_y=n-1-d_H^+(y)-d_H^-(y)\) counts nonadjacent vertices in \(Y\). For \(U\subseteq Y\), put
\[
 C_H(U)=\{z\in Y\setminus U:\text{there is no arc from }U\text{ to }z\}.
\]
Suppose there are integers \(q\ge 3\) and \(s\ge 1\) such that:

1. For every distinct \(y,z\in Y\) with no arc \(y\to z\), at least \(s\) distinct \(u\in Y\) satisfy \(y\to u\to z\).
2. For every \((q+1)\)-subset \(U\subseteq Y\), \(|C_H(U)|\le s\).
3. The following strict inequality holds:
\[
 \frac{\delta+2-q}{q}(b+1)> b+q-2.                                      \tag{1}
\]

Then **every** oriented graph \(D\) obtained by adjoining to \(H\) any independent set \(X\), with any orientation of any set of cross edges, has a Sullivan vertex. For (1) it suffices that \(\delta>q^2-q-2\), since \(q-2\ge 1\) and \(b\ge0\).

**Proof.** Suppose every vertex fails. Write \(a_y=d_H^+(y)\) and \(c_y=|N_D^+(y)\cap X|\). Call a pair \((y,x)\in Y\times X\) *missed* if \(x\to y\) but \(x\notin N^+_{2,D}(y)\). Condition 1 gives \(n-1-a_y=d_H^-(y)+\ell_y\) second out-neighbors of \(y\) in \(Y\). Thus its failure implies
\[
 |N^-_D(y)\cap X|-|N^+_{2,D}(y)\cap X|\ge \ell_y+1.
\]
In particular at least \(\ell_y+1\) pairs are missed at \(y\): additional second out-neighbors outside its in-neighborhood can only increase the number of missed in-neighbors.

Fix a missed pair \((y,x)\). Write \(P=N_D^+(x)\subset Y\), \(M=N_D^-(x)\subset Y\), \(R=Y\setminus(P\cup M)\), and \(C=C_H(P)\). The equality
\[
 |N^+_{2,D}(x)\cap Y|=n-|P|-|C|
\]
holds because \(X\) is independent, so every such two-step path uses an intermediate vertex in \(P\). Since \(x\) fails, \(|C|\ge |R|+1\). In particular \(C\ne\varnothing\). Pick \(z\in C\). As \(y\in P\), \(y\ne z\) and there is no \(y\to z\). Every \(u\) with \(y\to u\to z\) is outside \(P\), otherwise \(z\notin C\). It is outside \(M\), otherwise \(y\to u\to x\) reaches the missed \(x\) in two steps, and \(x\to y\) precludes a direct arc. Therefore these \(u\)'s lie in \(R\), so \(|R|\ge s\) and \(|C|\ge s+1\). If \(|P|\ge q+1\), any \((q+1)\)-subset \(U\subseteq P\) has \(C_H(U)\supseteq C\), contradicting condition 2. This forces \(|P|\le q\).

For a missed pair, \(M\) contains neither \(y\) nor any out-neighbor of \(y\) in \(H\), so \(|M|\le n-1-a_y\). The paths \(x\to y\to u\) reach at distance exactly two all \(c_y\) destinations in \(X\), and at least \(a_y-(|P|-1)\) destinations in \(Y\): only direct out-neighbors of \(x\) besides \(y\) can fail to count in the latter set. There is no return to \(x\), since \(x\to y\). Failure at \(x\) gives
\[
 n-1-a_y\ \ge\ |M|\ \ge\ a_y+c_y+2-|P|\ \ge\ a_y+c_y+2-q.               \tag{2}
\]
Every \(y\) has a missed pair, so the number \(E\) of arcs from \(Y\) to \(X\) satisfies
\[
 E=\sum_{y\in Y}c_y
 \le n(n-3+q)-2\sum_{y\in Y}a_y=n(q-2+b),
\]
using \(2\sum_y a_y=n(n-1)-\sum_y\ell_y\). On the other hand, at least \(n(1+b)\) missed pairs occur and each participating \(x\) occurs in at most its \(q\) out-neighbors. The participating \(x\)'s are distinct vertices, each with \(|M|\ge\delta+2-q\) by (2). Thus
\[
 E=\sum_{x\in X}d^-_D(x)\ \ge\ \frac{n(1+b)}q(\delta+2-q).
\]
This contradicts (1). The reasoning also covers empty \(X\) (already incompatible with every \(y\) having a missed pair). No condition is imposed on the size or cross neighborhoods of \(X\). \(\square\)

One useful form of condition 2 is a spectral one: if the adjacency matrix \(A\) of \(H\) satisfies \(\|A-aJ\|_{\rm op}\le K\sqrt n\) for fixed \(a>0,K>0\), then disjoint sets \(U,V\) with no arc from \(U\) to \(V\) satisfy \(|U||V|\le K^2 n/a^2\), by testing the two indicator vectors. If the ordered two-path lower bound is \(\alpha n\) for fixed \(\alpha>0\), one may take a fixed \(q\) with \(q+1>2K^2/(a^2\alpha)\) and \(s=\lfloor\alpha n\rfloor\). For large \(n\), condition 2 follows, and so does (1) since condition 1 forces \(\delta\ge s\): when some \(z\) is not an out-neighbor it does so by two paths, and otherwise \(d_H^+=n-1\). This gives a deterministic sufficient condition, not a claim that spectral jumbledness alone controls the count of every ordered pair.

## 2. All random oriented densities, including a sparse range

Independently for each unordered pair, put either directed arc with probability \(a=a_n\) **per direction**, or no arc with probability \(1-2a\). If \(0<a_n\le1/2\) and
\[
 \frac{a_n^3n}{\log n}\ \longrightarrow\ \infty,                            \tag{3}
\]
then with probability tending to one the sampled \(H\) is a universal core for all independent extensions.

Indeed let \(q=\lceil 4\log n/a\rceil\) and \(s=\lfloor a^2(n-2)/2\rfloor\). Then \(q=o(n)\), \(s\ge1\), and \(s/q\to\infty\). The number of core two-paths for each distinct ordered pair has law \(\mathrm{Bin}(n-2,a^2)\): distinct intermediate vertices expose disjoint unordered pairs. The out-degree at each vertex has law \(\mathrm{Bin}(n-1,a)\). Chernoff bounds and a union bound simultaneously give every two-path count at least \(s\) and \(\delta\ge a(n-1)/2\), since \(a^2 n/\log n\to\infty\).

A failure of condition 2 gives disjoint \(U,V\) with \(|U|=q+1\), \(|V|=s+1\), and no arc from \(U\) to \(V\). A union bound over those sets is at most
\[
 n^{q+1+s+1}(1-a)^{(q+1)(s+1)}
 \le n^{q+1-3(s+1)}=o(1).
\]
For \(a>1/4\), \(\delta=\Omega(n)\) and \(q=O(\log n)\), so the degree-only sufficient inequality holds. For \(a\le1/4\), the number of nonadjacent pairs is \(\mathrm{Bin}(\binom n2,1-2a)\); with probability \(1-o(1)\), \(b\ge(n-1)/3\). Since \(q=o(n)\) and \(q/\delta\to 0\) under (3), the two sides of \((\delta+2-q)/q>(b+q-2)/(b+1)\) tend respectively to infinity and to \(1\). This verifies (1) uniformly in either regime. No union bound over extensions is needed: the core event is independent of that quantification.

For \(a=1/2\) this says that almost every tournament is a universal oriented split core. The proportion of regular or almost regular tournaments goes to zero, already because the probability the out-degree of one fixed vertex is within \(1\) of \((n-1)/2\) is \(O(n^{-1/2})\).

## 3. Fixed-density adversarial robustness

For each fixed \(a\in(0,1/2]\), with probability tending to one the same conclusion holds **simultaneously** after deleting at most \(\eta n\) vertices of \(H\) and arbitrarily changing the state of at most \(\eta n\) incident unordered pairs at each remaining vertex, for a fixed positive \(\eta=\eta(a)\). Pair-state edits may add, delete or reverse arcs, still without digons.

To see this, choose \(q\ge3\) fixed with \((1-a)^{q+1}<a^2/32\) and \(\eta=a^2/[64(q+1)]\). Before edits, uniform ordered two-path counts are at least \(a^2 n/3\), and \(\delta\ge an/3\), with probability \(1-o(1)\). For a fixed \(U\) of size \(q+1\), the count \(|C_H(U)|\) is \(\mathrm{Bin}(n-q-1,(1-a)^{q+1})\). A Chernoff upper-tail bound and the polynomial number of \(U\)'s give \(|C_H(U)|\le a^2n/8\) for all these sets with probability \(1-o(1)\). Each ordered two-path count loses at most \(3\eta n\): at most \(\eta n\) removed intermediates, and at most \(2\eta n\) intermediates from altered pairs incident to its endpoints. Any \(|C_H(U)|\) increases by at most \((q+1)\eta n\), since each new common non-receiver needs a changed pair incident to at least one of the \(q+1\) vertices in \(U\). These bounds leave conditions 1 and 2 with \(s=\lfloor a^2 n/4\rfloor\); the old \(n\) is fine in this choice of the integer \(s\), and condition 1 has margin. The minimum remaining out-degree is at least \(an/3-2\eta n\), which is large enough for (1) without using the missing degree. Corollary applies now to every independently appended \(X\) and arbitrary cross arcs.

## 4. Why the extension quantifier is substantive

For instance, start with a sufficiently large tournament from §2, and for each core vertex \(y\) add two independent twins \(x_y,x'_y\) whose sole out-neighbor is \(y\) and whose in-neighbors are exactly \(N_H^-(y)\). There are no arcs in all of \(X\). No core vertex \(y\) can reach its own twins within two steps, since their in-neighbors in the core are disjoint from \(N_H^+(y)\). No twin can reach its partner within two steps either. Thus the resulting graph has **no global 2-king**, even though the core itself has all vertices as 2-kings. It is not a complete split graph, or even a multipartite tournament: for a core arc \(y\to z\), \(z\) is nonadjacent to \(x_y\) and adjacent to \(x_z\), even though \(x_y,x_z\) are nonadjacent. For typical large \(H\), each \(y\) has at least two out-neighbors, so each \(x_y\) has at least two non-neighbors in the core. No alternative oriented split partition can move any \(x_y\) into the clique (it would force two core vertices outside the clique, an impossibility since they are adjacent). Nor can it move a core \(y\) into \(X\) while keeping \(x_y\) there. Hence it really has the same non-(almost)-regular tournament part. This example only separates scopes; the theorem allows arbitrary cross-arc patterns, not just twins.

## 5. Exact target and prior

- [Sullivan, 2006, §6.1.3, Conjecture 6.6, p. 7](https://arxiv.org/pdf/math/0605646#page=7) asks the general finite oriented-graph question with the shortest directed distance convention on p. 1. The statement here does not resolve all split graphs, let alone all oriented graphs. This is not the Seymour out/out inequality.
- [Ai–Gerke–Gutin–Wang–Yeo–Zhou, J. Graph Theory 105 (2024), 413–426, DOI 10.1002/jgt.23050](https://doi.org/10.1002/jgt.23050), [arXiv:2306.03493v2](https://arxiv.org/html/2306.03493v2): §4, Theorems 13–15 and 17 in v2, covers singleton \(X\), complete oriented splits, and regular or almost-regular tournament part. Their complete-split proof also picks an in-neighbor missed from distance two, and their regular proof equates the two ways to count arcs crossing the partition. The new step here uses many 2-path intermediates to charge missing cross-neighbors, forcing all missed types to have bounded out-degree; the two cross counts then contradict. Their random-oriented result concerns the sampled graph itself, and does not append adversarial vertices; their concluding §5 explicitly leaves general oriented splits open.
- [Zhao, Applied Mathematics and Computation 524 (2026), 130033](https://www.sciencedirect.com/science/article/pii/S0096300326000858), gives more small-side split cases, in particular arbitrary split graphs with \(|X|=2\) or \(|Y|\le5\) after excluding sources. Its scope does not cover arbitrary \(X\) and arbitrarily large irregular tournament parts.
- [Espuny Díaz–Girão–Granet–Kronenberg, Random Structures & Algorithms 66 (2025), e21251, arXiv:2403.02842v2, Appendix A, Theorem 9](https://arxiv.org/html/2403.02842v2#A1) proves that asymptotically almost every \(G(n,p)\), \(\limsup p<1/2\), satisfies Sullivan for **every orientation of the whole sampled graph**. We sample a random orientation of the **core**, with density parameter \(p=2a\) up to \(1\), then permit **every arbitrary independent extension**. Neither uniformity is the same as the other. [Second neighborhood via probabilistic argument, Discrete Applied Mathematics (2024)](https://www.sciencedirect.com/science/article/pii/S0166218X24001276) counts Sullivan vertices in an ordinary random tournament, not arbitrary extensions.
- [Wang's November 2026 seminar announcement](https://mc.hunnu.edu.cn/info/1577/8958.htm) claims all multipartite tournaments, without a proof in the announcement. The present extensions need not be orientations of complete multipartite graphs, even when their cores are tournaments. Exact-title, oriented-split, quasirandom and robust-random searches returned no prior universal-core criterion in the above sense; novelty remains provisional.