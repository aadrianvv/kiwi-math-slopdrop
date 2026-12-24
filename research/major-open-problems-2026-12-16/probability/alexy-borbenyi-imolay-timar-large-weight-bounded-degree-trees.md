# Large horizontal conductance connects the FUSF on every bounded-degree tree of bags

Let \(T\) be any infinite tree of maximum degree \(\Delta<\infty\), and \(H\) any finite connected graph on \(m\) vertices with fixed positive edge weights \(a_e\). Give the horizontal edges of \(T\times H\) conductance \(w a_e\), and the matching edges conductance 1. Let \(0=\lambda_1<\lambda_2\le\cdots\le\lambda_m\) be the eigenvalues of the \(a_e\)-weighted Laplacian of \(H\), and put
\[
             p(w)=\min\left(1,\sum_{i=2}^{m}\frac{\Delta}{\Delta+w\lambda_i}\right).
\]
If \((\Delta-1)p(w)<1\), the free uniform spanning forest (FUSF) is connected almost surely. In particular
\[
             w>\Delta(\Delta-1)\sum_{i=2}^{m}\frac1{\lambda_i}
\]
suffices. The path between any fixed pair also has an exponential tail for its excursion distance from the base geodesic, at each parameter satisfying the strict bound. For \(m=1\) the forest is the base tree; if \(T\) is finite the forest is the spanning tree of the finite product.

[Alexy–Borbényi–Imolay–Timár, arXiv:2011.12904, Theorems 1.3 and 3.1](https://arxiv.org/pdf/2011.12904#page=9), [published doi:10.1214/22-ECP453](https://doi.org/10.1214/22-ECP453), prove large-weight connectivity for regular finite connected \(H\) on a regular base tree by loop erasure. The present argument removes both regularity assumptions, permits arbitrary fixed weights in the cross-section, and gives the displayed resistance threshold. Together with the [small-weight theorem](alexy-borbenyi-imolay-timar-small-weight-disconnection-all-cross-sections.md) for \(T=T_k\) and \(m\ge3\), this gives both endpoint regimes in the general weighted regular-base model. It does not assert monotonicity or the uniqueness of a transition as \(w\) varies.

## Proof

In a finite connected base subtree, let \(B\) be one bag with base degree \(d_B\), and let \(X_B\) count the horizontal edges chosen in the weighted uniform spanning tree. For each horizontal edge \(e\), its inclusion probability is its conductance times its effective resistance, by the transfer-current theorem. Contract all vertices outside \(B\) to one grounded vertex. Rayleigh monotonicity says this only decreases resistance. Each vertex of \(B\) now has \(d_B\) parallel unit shunts to ground, so the grounded Laplacian is \(wL_H+d_B I\). With \(\mathbf b_e\) the incidence vector of a horizontal edge,
\[
 \mathbb E X_B\ \ge\ \sum_{e\in E(H)} w a_e\,\mathbf b_e^\top
      (wL_H+d_B I)^{-1}\mathbf b_e
 \ \ge\ \operatorname{tr}\big[wL_H(wL_H+\Delta I)^{-1}\big].
\]
The case \(d_B=0\) just means the finite product has one bag; \(X_B=m-1\). These are the standard weighted-network [transfer-current and Rayleigh identities](https://rdlyons.pages.iu.edu/pdf/usf.pdf). The trace inequality may also be read eigenvalue by eigenvalue, since \(d_B\le\Delta\).

A bag is called bad if its chosen horizontal forest is disconnected. Since horizontal edges form a forest, this is equivalent to \(X_B<m-1\). Its indicator is bounded by the nonnegative integer \(m-1-X_B\), so the bad probability is at most \(p(w)\), uniformly in the finite exhaustion and then in the FUSF by the cylinder limit. Bad events in distinct bags are decreasing events of disjoint horizontal edge sets. A finite weighted spanning tree is a projection determinantal measure, hence negatively associated by [Lyons, *Determinantal probability measures*, Theorem 6.5](https://rdlyons.pages.iu.edu/pdf/bases.pdf#page=21); the property for these finite sets survives the free limit. Negative association also applies to decreasing events by taking complements, and iterating the inequality on distinct bags bounds the probability that any prescribed \(s+1\) distinct bags are all bad by \(p(w)^{s+1}\). At any base vertex there are at most \(\Delta(\Delta-1)^{s-1}\) simple \(s\)-edge paths. Thus the probability that a bad cluster from that vertex reaches distance \(s\) is bounded by \(\Delta(\Delta-1)^{s-1}p(w)^{s+1}\). The strict hypothesis and a countable union show that every bad cluster is finite almost surely.

Fix two specified product vertices and their base geodesic \(P\). Adjoin to \(P\) every bad cluster intersecting it, and then every neighbor of each bad vertex in that finite union. The result is a finite connected base subtree \(S\). Every boundary bag of \(S\) (incident to an edge leaving \(S\) in \(T\)) is good: all neighbors of all the bad vertices in the first union were added, and any newly added vertex is good, as an adjacent bad vertex would already lie in one of those clusters. There are only countably many possible finite \(S\).

For each deterministic \(S\) containing \(P\), the event that all its boundary bags are good but the two vertices are not connected in \(S\times H\) is a finite-edge cylinder event. It is impossible in every finite spanning tree on a sufficiently large base subtree. Indeed every component of the base outside \(S\) attaches to \(S\) at only one bag. Replace any excursion of the spanning-tree path into that component by a horizontal route in its good attaching bag, obtaining a walk inside the product on \(S\) and hence an inside path. The impossible cylinder event has probability zero in the FUSF. Taking the countable union over \(S\) proves the two vertices are connected almost surely, and another countable union proves connectivity of the forest.

For the excursion tail, the above choice of \(S\) can leave the \(s+1\) neighborhood of \(P\) only if a bad cluster from some vertex of \(P\) reaches beyond distance \(s\) from that vertex. The preceding geometric bound and a union bound over \(P\) give the asserted exponential tail. In the forest any found inside path equals its unique path, so this is a bound on the actual path rather than just on a choice of connecting walk.
