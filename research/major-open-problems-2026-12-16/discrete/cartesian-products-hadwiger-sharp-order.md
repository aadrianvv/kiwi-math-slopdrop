# The sharp order of the Hadwiger number of a hypercube and bounded-factor Cartesian products

Research note, 18 December 2026.

**Theorem.** For every integer \(M\ge2\), uniformly over connected simple graphs \(H_1,\ldots,H_d\) of orders between \(2\) and \(M\),
\[
 \eta(H_1\square\cdots\square H_d)
 \asymp_M \sqrt{d\,\prod_{i=1}^d |V(H_i)|}.
\]
In particular the Hadwiger number of the \(d\)-cube is \(\Theta(\sqrt d\,2^{d/2})\). Here \(\eta\) denotes largest clique *minor*: branch sets are disjoint and connected and each pair has an edge between them. The constants depend only on the order bound \(M\), with no uniformity claimed as \(M\to\infty\).

[Wood, *Clique minors in Cartesian products of graphs*, NYJM 17 (2011), §8, p. 654](https://nyjm.albany.edu/j/2011/17-28v.pdf#page=28) reports Kotlov's 2001 bounds \(\Omega(2^{d/2})\) and \(O(\sqrt d\,2^{d/2})\) and credits the product and connected-domination methods in nearby regimes. The decisive external input here is [Benedict Randall Shaw, *Completely independent spanning trees in the hypercube*, arXiv:2412.11780, Theorems 1.1–1.3 and Lemma 2.1](https://arxiv.org/abs/2412.11780). The new step below is a Cartesian-product transfer of these disjoint tree interiors to a complete bipartite minor at a multiplicatively balanced split. Targeted searches by theorem statement and citation found no previous result using this transfer to give the sharp order. The exact leading constant is not claimed. This is not the bounded-edge minor-universality question of Benjamini–Kalifa–Tzalik: knowing that every graph with at most \(m\) edges is a minor can be strictly stronger than knowing a large clique minor, and the parameters differ here.

## 1. A product transfer

Let \(A,B\) be nonempty connected finite graphs. Suppose \(A\) has \(t\ge2\) pairwise vertex-disjoint connected dominating sets. Keep \(s=\lfloor t/2\rfloor\) of smallest cardinality, say \(D_1,\ldots,D_s\). Their union has at most half the vertices (its cardinality is at most \(s/t\) times the total of all \(t\) cardinalities). Set \(X=V(A)\setminus\bigcup_i D_i\).

In \(A\square B\), take the branch sets
\[
 \{x\}\times V(B)\quad(x\in X),\qquad
 D_i\times\{y\}\quad(1\le i\le s,\ y\in V(B)).
\]
The first family is connected by connectedness of \(B\); the second by connectedness of \(D_i\). All the branch sets are mutually disjoint. For each pair of indices \(x;(i,y)\), choose a neighbor \(a\in D_i\) of \(x\), which exists because \(x\notin D_i\) and \(D_i\) dominates \(A\). The edge \((x,y)(a,y)\) joins the corresponding branch sets. This gives a \(K_{|X|,s|V(B)|}\) minor, and therefore a clique minor of order at least \(\min\{|X|,s|V(B)|\}+1\). For the latter standard fact about \(K_{p,q}\), pair up \(\min(p,q)-1\) left/right vertex pairs into two-vertex branch sets, and keep one singleton on each side. Every pair of resulting branch sets is adjacent.

## 2. Uniform balanced splitting

Write \(N=\prod_{i=1}^d |V(H_i)|\). For large \(d\) we have \(N\ge2^d>d\). Take the shortest initial product \(A\) whose order is at least \(\sqrt{dN}\), and let \(B\) be the remaining product (the empty product is the one-vertex graph). Since each factor order is at most \(M\),
\[
 \sqrt{dN}\le |V(A)|<M\sqrt{dN},\qquad
 M^{-1}\sqrt{N/d}<|V(B)|\le\sqrt{N/d}.
\]
The number of factors in \(A\) is at least \(\log(\sqrt{dN})/\log M\ge d\log 2/(2\log M)\). There are only finitely many isomorphism types of connected simple graphs of orders \(2,\ldots,M\). One fixed type \(H\) appears in \(A\) at least \(c_M d\) times. Permuting factors gives \(A=H^{\square k}\square A'\) for \(k\ge c_Md\), with \(A'\) connected. The threshold in Shaw's result can be taken uniformly over the finitely many possible \(H\).

By Shaw's theorem, \(H^{\square k}\) has \(\Omega_M(d)\) completely independent spanning trees. Their sets of nonleaf vertices are pairwise disjoint by his Lemma 2.1. Each interior induces a connected dominating set: the path between two nonleaf vertices does not use leaves, and every leaf is adjacent to a nonleaf vertex in a tree on at least three vertices. Taking the Cartesian product of each interior with all of \(A'\) gives equally many disjoint connected dominating sets of \(A\), since both connectivity and domination hold at each fixed \(A'\)-coordinate. The transfer in §1 now applies: \(|X|\ge |V(A)|/2\) and \(s|V(B)|\ge c'_M d\sqrt{N/d}\), giving the asserted lower bound. Finite small \(d\) can be covered by decreasing the constant depending on \(M\).

Finally the product has at most \(\frac12(M-1)dN\) edges, and a clique minor of order \(q\) requires distinct crossing edges between every pair of its branch sets, so \(\binom q2\) cannot exceed that number. This proves the matching upper bound.