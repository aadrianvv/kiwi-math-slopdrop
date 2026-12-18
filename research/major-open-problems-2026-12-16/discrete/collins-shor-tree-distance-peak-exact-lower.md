# The exact lower endpoint of the Collins–Shor tree-distance peak conjecture

Research draft, 18 December 2026. For a tree \(T\) of order \(n\), write \(D_T\) for its distance matrix, and set
\[
 P_T(z)=-2^{2-n}\det(2zI-D_T),\qquad d_k(T)=[z^k]P_T(z).
\]
The normalized sequence is \(d_0,\ldots,d_{n-2}\), in the exact convention of [Aalipour et al., ELA 34 (2018), Conjecture 1.2](https://jupiter.math.nycu.edu.tw/~chlin/Publications/Articles/GRWCds1.pdf#page=4), and [Wagner, Conjecture 2.7](https://arxiv.org/html/2104.14516#S2.SS4). The conjecture goes back to [Collins 1989](https://doi.org/10.1016/0166-218X(89)90044-9), published Conjecture 9, credited to Peter Shor. This manuscript proves the missing exact lower endpoint. The [companion upper proof](collins-shor-tree-distance-peak-upper.md) proves the exact ceiling endpoint in those same final statements; the early stronger upper-floor wording is not claimed.

**Theorem.** Put \(m=\lfloor n/2\rfloor\) and let \(S_n\) be the star. For every tree of order \(n\ge3\),
\[
 d_m(T)-d_{m-1}(T)\ \ge\ d_m(S_n)-d_{m-1}(S_n)\ >0.
\]
In particular, the known unimodality places every peak at or above \(m\).

## 1. The exact leaf increment

Write \(X=1+z\). For a tree \(U\), let \(L_U\) be the Laplacian, \(\tau_x=2-\deg_U(x)\), and \(b_U=\det(I+zL_U)\). The Graham–Lovász inverse and determinant formulas give, for \(s=|U|\ge2\),
\[
 P_U=b_U\bigl(s-1-z\tau^{\mathsf T}(I+zL_U)^{-1}\tau\bigr).
 \tag{1}
\]
Adjoin one leaf to vertex \(u\) of \(U\), forming \(T\). Root \(U\) at \(u\), and let the branches \(B\) be the components of \(U-u\). To each branch attach one artificial ground vertex by an edge to its root \(v\). Define \(A_B\) as the incidence matrix of this branch with ground, with the ground row removed: internal edges point from parent to child and the ground edge points to \(v\). It is square of order \(|B|\). Let \(c_B\) equal one on the internal edge columns and zero on the ground edge column. Put
\[
 F_B=\det(I+z A_B^{\mathsf T}A_B),\qquad
 H_B=c_B^{\mathsf T}\operatorname{adj}(I+z A_B^{\mathsf T}A_B)c_B.
\]
Then
\[
 \Delta_T:=P_T-XP_U=(1+4z)\prod_BF_B+
             z\sum_B H_B\prod_{B'\ne B}F_{B'}.                \tag{2}
\]

To verify (2), abbreviate \(R=(I+zL_U)^{-1}\), \(e=e_u\), \(a=\tau^{\mathsf T}R\tau\), \(t=e^{\mathsf T}R\tau\), \(r=e^{\mathsf T}Re\), \(b=b_U\). On eliminating the new leaf of \(I+zL_T\), the old block becomes \(R^{-1}+(z/X)ee^{\mathsf T}\), the effective charge is \(\tau-e/X\), and the quadratic form contributes an additional \(1/X\) from the new leaf. Sherman–Morrison in (1) gives
\[
 \Delta_T=b\{1+2zt+z(s-1)r-z^2(ar-t^2)\}.
\]
Next eliminate the old root \(u\). If \(J=(I+zL_U)_{\widehat u,\widehat u}\), \(\ell\) indicates the roots of branches, and \(\tau_0\) is the old charge off \(u\), then
\[
 br=\det J,\quad 1/r=1+z\deg_U(u)-z^2\ell^{\mathsf T}J^{-1}\ell,\quad
 t/r=\tau_u+z\ell^{\mathsf T}J^{-1}\tau_0,\quad
 a-t^2/r=\tau_0^{\mathsf T}J^{-1}\tau_0.
\]
The block on \(B\) in \(J\) is \(I+z A_B A_B^{\mathsf T}\), and \((\tau_0-\ell)|_B=A_B c_B\). Since \(s-1-\deg_U(u)=\sum_B (|B|-1)\), the displayed expression for \(\Delta_T\) becomes \(\det J\) times \(1+4z+\sum_B z c_B^{\mathsf T}(I+z A_B^{\mathsf T} A_B)^{-1}c_B\), as claimed.

## 2. Positive path expansion

In a branch with ground, subdivide every edge, then remove the ground vertex, leaving the right-hand node of the ground edge as a leaf attached to the root. Call this bipartite tree \(G_B\); its left nodes are the real original vertices, and its right nodes are the edge-nodes, including ground. For a graph \(G\), write \(M_G(z)=\sum_M z^{|M|}\) for its matching polynomial with positive coefficients. Cauchy–Binet gives \(F_B=M_{G_B}\): square incidence minors of a forest are zero or \(\pm1\) and nonzero precisely when the corresponding bipartite induced graph has a perfect matching (then unique).

Give the branch root and artificial ground both depth zero, and every real descendant its usual depth. For a nonempty path \(P\) in the branch including ground, let \(p\) be its number of edges, \(W(P)\) the set of its real original vertices, and \(U(P)\) the union of \(W(P)\) and its \(p\) edge-nodes. If \(v_0,v_p\) are the ends, let \(w(P)=(\operatorname{depth}(v_p)-\operatorname{depth}(v_0))^2\). Count paths without orientation. Then
\[
 H_B=\sum_P w(P)\,z^{p-1} M_{G_B-U(P)}(z).             \tag{3}
\]

Indeed \(H_B\) is the coefficient of \(t\) in \(\det(I+z A_B^{\mathsf T}A_B+t c_B c_B^{\mathsf T})\). Cauchy–Binet expands it over selected original rows \(I\) and edge columns \(E\), \(|E|=|I|+1\), with squared determinant of these rows followed by \(c_B|_E\), and power \(z^{|I|}\). For a nonzero determinant the bipartite forest induced by \(I\) and \(E\) has one component with one more right than left node; all others are balanced. In the exceptional component either there is one isolated right node, or the right degrees, which are at most two, have total deficit two from degree two. In the latter case there are exactly two right leaves. The path between them, extended at both ends to the original vertices outside the selected rows (possibly ground), determines \(P\). In the isolated case \(P\) is just that original edge. The original rows on the interior of \(P\) are all selected, while its end rows are unselected; all selected edge-nodes on \(P\) are present.

Any matching of \(G_B-U(P)\) gives the remaining selected endpoints in a minor. Its selected subforest is balanced componentwise; any incidences to \(P\) attach such components at at most one point, since the ambient graph is a tree. In the enlarged minor, omit any one right node on \(P\). The internal original vertices and the remaining right nodes along \(P\) have a perfect matching, and the off-path selected endpoints have the chosen perfect matching. Both matchings are unique by acyclicity. Conversely deleting any one path right node from a nonzero minor leaves those same two matching pieces: all other path right nodes have neighbors only among the path interior rows (the end rows are absent), so these match to every such row. Finally the signed cofactors of the extra row form a null vector of the selected incidence rows. Up to common sign it is the unit flow along \(P\), zero off it, because the constructed cofactor is \(\pm1\). Its scalar product with \(c_B\) is the signed depth difference. There are \(p-1\) selected path interior rows and one further selected original row per residual matching edge. This proves (3), including paths of weight zero.

## 3. Centering and the only adverse terms

Let \(i\ge3\) be the order at one leaf-addition step from (2), and let \(G\) be the disjoint union of the \(G_B\). It has \(b=i-2\) original vertices. Its fixed perfect matching pairs each edge-node to its real child; ground edge-nodes match branch roots. An edge off this fixed matching joins an internal edge-node to its parent. Thus a chosen off-matching edge uses two fixed pairs, at the endpoints of the associated original internal edge. After conditioning on the off-matching set \(Q\) (itself a matching), any subset of the remaining fixed edges is allowable. The contribution is \(z^{|Q|}X^r\), where \(r\) is the number of unblocked fixed edges; in \(G\) one has \(r\ge b-2|Q|\).

For a path term of \(zH_B\prod_{B'\ne B}F_{B'}\), the removal \(U(P)\) blocks exactly the fixed pairs indexed by \(W(P)\), since each removed edge-node is matched to a real child on the path. Write \(\gamma=1\) if \(P\) ends at ground, else zero, so \(|W(P)|=p+1-\gamma\). Condition on a residual off-matching set \(Q\) in \(G-U(P)\). Its term is
\[
 w(P)z^{p+|Q|}X^r,\qquad r\ge b-(p+1-\gamma)-2|Q|.
 \tag{4}
\]
A binomial term \(z^a X^r\) has center \(a+r/2\) and is nondecreasing up to that center (in particular at adjacent integers straddling it symmetrically). Multiply \(\Delta_T\) by \(X^{n-i}\) for any final order \(n\ge i\). The \((1+4z)\prod F_B\) terms all have center at least \((n-1)/2\), by \(1+4z=X+3z\). For path terms (4), twice the new center is at least \(n-2+p-1+\gamma\). Therefore for odd \(n\) every path term has nonnegative difference at indices \(m-1,m\). For even \(n\), the only potentially adverse terms come from \(p=1,\gamma=0\) and equality in the bound on \(r\). Equality means that the original edges of \(Q\) use pairwise disjoint endpoints, none in \(W(P)\). Equivalently add the internal edge \(e\) of this path to obtain a matching \(Q'\) of original internal edges and distinguish \(e\in Q'\). The adverse term has weight one and after smoothing is
\[
 z^q X^R,\qquad q=|Q'|,\quad R=n-2-2q.
 \tag{5}
\]
This characterization is a bijection, since \(Q'\setminus\{e\}\) gives a valid off-matching on the complement of the single-edge path.

## 4. Paying all adverse terms at once

Assume \(n\) even. For each adverse pair \((Q',e)\), let \(e=u v\) point to child \(v\). If it exists, \(w\) is the real parent of \(u\) in the branch; if it exists, \(h\) is the real parent of \(w\). A real vertex is called used when incident to an edge of \(Q'\). Choose the indicated path starting at \(v\), and remove its indicated terminal edges from \(Q'\), obtaining \(Q\) as the leftover off-matching. Artificial ground edges are traversed but never belong to \(Q'\).

| Case | Criterion | Path after starting at \(v\) | Edges dropped | New term without its weight after smoothing | Weight |
|---|---|---|---|---|---|
| A | \(u\) is the branch root | \(v,u,\text{ground}\) | \(e\) | \(z^{q+1}X^R\) | \(1\) |
| B | \(w\) exists and is used by \(e'\in Q'\) | \(v,u,w,\text{other end of }e'\) | \(e,e'\) | \(z^{q+1}X^R\) | \(1\) or \(9\) |
| C | \(w\) is unused and is the branch root | \(v,u,w,\text{ground}\) | \(e\) | \(z^{q+2}X^{R-1}\) | \(4\) |
| D | \(w\) is unused, \(h\) exists and is used by \(e'\in Q'\) | \(v,u,w,h,\text{other end of }e'\) | \(e,e'\) | \(z^{q+2}X^{R-1}\) | \(4\) or \(16\) |
| E | \(w,h\) both exist and are unused | \(v,u,w,h\) | \(e\) | \(z^{q+2}X^{R-2}\) | \(9\) |

All displayed paths are simple: \(e'\) cannot run back down the path because \(u\) is used by \(e\), and in D the intermediate vertex \(w\) is unused. The leftover off-edges form a matching of original edges disjoint from the real path vertices, and hence are allowable in the complement. In (4) they block two distinct pairs per chosen edge, all outside the removed ones; this proves the exact listed powers. The depth weights follow by taking the squared end depth difference, with no increment at the ground edge.

For any chosen term \((P,Q)\) from this table, the deeper endpoint identifies \(v\). Cases A and C are unique by ground and length, and D by length four. Among nonground length three paths, B and E are each individually injective (reconstruct the one or two dropped terminal edges from the case and \(P\)); they can collide only for a monotone path, which has weight nine. Thus it suffices to allocate one unit of the weight to each A/B/C/D deficit, and four units to each E deficit. This uses at most five when B and E collide.

To check those costs, write \(R=2t\) in (5); the relevant upper index in that factor is \(m-q=t+1\). Its negative difference has magnitude
\[
 A_t=\binom{2t}{t}-\binom{2t}{t+1}
     =\frac{1}{t+1}\binom{2t}{t}.
\]
The \(z^{q+1}X^R\) term gives \(+A_t\). The \(z^{q+2}X^{R-1}\) term also gives \(+A_t\), from \(\binom{2t-1}{t-1}-\binom{2t-1}{t-2}\), with \(t\ge1\) whenever used. Finally the \(z^{q+2}X^{R-2}\) term gives
\[
 \binom{2t-2}{t-1}-\binom{2t-2}{t-2}
 =\frac{t+1}{2(2t-1)}A_t\ \ge \ \tfrac14 A_t,
\]
again with \(t\ge1\). Binomial coefficients outside their support are zero. This pays all adverse terms using only marked paths of length at least two. The construction uses none of the \((1+4z)\prod F_B\) budget.

## 5. Unrolling and the star benchmark

The empty off-matching term in \((1+4z)\prod F_B\) is precisely \((1+4z)X^{i-2}\). By §§3–4, after multiplying by \(X^{n-i}\), the rest of \(\Delta_T\) has nonnegative difference at \(m-1,m\) in either parity. Every tree reduces by successively deleting leaves to the two-vertex tree, whose polynomial is \(1-4z^2\). Unrolling (2) therefore bounds \(d_m(T)-d_{m-1}(T)\) below by the same difference for
\[
 X^{n-2}\{1-4z^2+(n-2)(1+4z)\}
  =X^{n-2}\{(n-1)+4(n-2)z-4z^2\}.
\]
This is exactly the polynomial for the star, by always adjoining at its center: each branch then has one vertex, \(F_B=X\) and \(H_B=0\). For \(n=2r+2\) with \(r\ge1\), the difference is
\[
 \binom{2r}{r}\frac{(3r-2)(2r+1)}{(r+1)(r+2)}>0.
\]
For odd \(n=2r+3\), \(r\ge0\), it is
\[
 \frac{8\binom{2r+1}{r}}{r+2}
    \left(2r+1-\frac{2r}{r+3}\right)>0.
\]
This proves the theorem for all \(n\ge3\), including the two parity seams.
