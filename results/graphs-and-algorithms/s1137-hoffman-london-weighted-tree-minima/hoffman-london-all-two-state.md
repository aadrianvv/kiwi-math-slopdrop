# Paths minimize every homogeneous two-state partition function on trees

Research manuscript, 17 December 2026. Independent proof audit passed; literature priority remains provisional. A full answer to the clique-bouquet subproblem [Galvin–Marmorino–McMillon–Nir–Redlich, Problem 6.5](https://arxiv.org/html/2512.23828v1#S6), as well as a genuinely broader two-state theorem. Does not settle complete multipartite targets with three or more distinct part sizes or general Hoffman–London graphs. 

**Theorem.** Let \(w_1,w_2>0\) be vertex weights, \(B\) any symmetric entrywise nonnegative \(2\times2\) real interaction matrix, and \(Z(T)\) the homogeneous partition function on a tree, with \(w_i\) per vertex in state \(i\) and \(B_{ij}\) per edge between states \(i,j\). Then \(Z(T)\ge Z(P_n)\) for every \(n\)-vertex tree \(T\). If \(B_{12}>0\), at least one of \(B_{11},B_{22}\) is positive, and the two weighted row sums \(d_i=\sum_j B_{ij}w_j\) differ, the path is the unique minimizer. In the remaining cases the partition function is tree-independent or is the balanced bipartition objective described below.

For a finite target graph, this applies to any equitable partition into two classes \(C_1,C_2\): set \(w_i=|C_i|\), \(M_{ij}\) equal to the number of neighbors in class \(j\) of each vertex of class \(i\), and \(B_{ij}=M_{ij}/w_j\). Equitability gives the usual exact rooted-message recursion for trees, and \(w_iM_{ij}=w_jM_{ji}\) by counting edges (each loop counts as one neighbor at its vertex). Thus the ordinary unweighted target is Hoffman–London. An equitable partition need not arise from automorphisms.

## 1. Rooted transfer facts

Write \(M=B\operatorname{diag}(w)\), \(d=M\mathbf 1\); \(M\) is self-adjoint in \(\langle x,y\rangle_w=\sum_i w_i x_i y_i\). For a rooted tree \(X\) let \(f_X\) be its message with the root state fixed and root weight omitted: \(f_X=\prod_{\text{children }Y}(M f_Y)\) coordinatewise. The total is \(\langle\mathbf1,f_X\rangle_w\). Every coordinate is positive when \(B_{12}>0\). Endpoint-rooted paths with \(\ell\) edges have message \(p_\ell=M^\ell\mathbf1\).

If \(B_{12}=0\) (no crossing between states), or \(d_1=d_2\) (constant row sum), the value is tree-independent. If \(\operatorname{tr}M=0\) and \(B_{12}>0\), the two diagonals vanish. For bipartition sizes \(r,n-r\), the value is \(B_{12}^{n-1}(w_1^r w_2^{n-r}+w_2^r w_1^{n-r})\), minimized by the balanced path, with any balanced tree also minimizing when \(w_1\ne w_2\). The one-vertex instance of each formula is interpreted directly.

In the rest, relabel so \(d_2>d_1>0\), \(B_{12}>0\) and \(\operatorname{tr}M>0\). Applying \(M\) to a vector with coordinate ratio \(r=f_2/f_1\) sends this ratio to
\[
 g(r)=\frac{M_{21}+M_{22}r}{M_{11}+M_{12}r},\qquad g(1)=D=d_2/d_1>1.
\]
If \(\det M\ge0\), this function is nondecreasing. All rooted nontrivial messages then have ratio strictly above 1 by induction using \(g(r)\ge g(1)>1\) on \(r\ge1\). This same induction works when \(\det M<0\) but \(g(r)>1\) for all finite \(r\ge1\). In either case all nontrivial KC moves strictly increase \(Z\), by the symmetric two-end identity below and positivity of the cross-endpoint path weight. That positivity follows by crossing once between states and staying at a state with positive diagonal for the required surplus steps. The path is the least element of the KC tree order [Csikvári, §2](https://csikvarip.web.elte.hu/csikvarin2002uj.pdf#page=3), proving the claim in this regime. The first regime also follows from the earlier increasing-columns proof, since \(\det M\ge0\) and \(d_2>d_1\) imply \(M_{22}\ge M_{12}\).

Otherwise \(\det M<0\), \(g\) is strictly decreasing, and there is a unique \(r_*>1\) with \(g(r_*)=1\). In fact \(r_*>D\): Cayley–Hamilton gives \(p_2=(\operatorname{tr}M)d+(-\det M)\mathbf1\), so \(g(D)>1\). Further, \(p_\ell(2)>p_\ell(1)\) for every \(\ell\ge1\), since the coefficient of \(d\) in \(p_\ell\) is strictly positive by the same two-term recurrence with positive coefficients.

**Symmetric connector identity.** A bare path between two endpoints has symmetric weighted joint matrix \(K_{ij}\) including both endpoint weights. This remains true for a two-edge path whose middle vertex carries arbitrary unchanged rooted attachments: let \(c\) be their product message; then \(K=\operatorname{diag}(w)M\operatorname{diag}(c)M\) is symmetric. Its offdiagonal is positive (use the cross edge, a positive diagonal, and \(c>0\)). If at the first endpoint one keeps attachment \(X\) and can move a second attachment \(Y\) from there to the second endpoint, which carries \(V\), the change “before minus after” is
\[
 \sum_{i,j} K_{ij}X_iV_j(Y_i-Y_j)
   = K_{12}(Y_2-Y_1)(X_2V_1-X_1V_2).                 \tag{1}
\]
Here \(X,Y,V\) denote root-weight-excluding messages. The usual KC identity is the special case \(V=\mathbf1\); the fixed middle decoration is the only extension needed.

For later use the ordinary weighted star inequality \(Z(P_{k+1})\le\langle\mathbf1,d^{\odot k}\rangle_w\) is elementary. For \(k\ge2\), use the reversible stochastic kernel \(P_{ij}=M_{ij}/d_i\), stationary with \(\pi_i\propto w_i d_i\), along a \(k\)-edge path. Its path partition function is \((\sum_i w_i d_i)\mathbb E_\pi[\prod_{\ell=1}^{k-1}d(X_\ell)]\), by canceling row sums and the root normalization. Hölder bounds this expectation by \(\mathbb E_\pi d(X_0)^{k-1}\), giving the star bound. The \(k=1\) case is equality.

## 2. Strict minimization in the antitone case

Assume inductively strict minimization for smaller orders for the fixed \(M,w\); orders at most 3 are trivial. If there is a nonpath with \(Z(T)\le Z(P_n)\), there is a **globally minimizing nonpath**. Choose among globally minimizing nonpaths a tree with maximal Wiener index (sum of unordered pair distances).

Take a leaf \(u\) of the nonleaf core (the subtree induced by the vertices of degree at least 2). It has \(k\ge1\) ordinary leaf neighbors and one other neighbor \(v\). In the case of a one-vertex core choose any of the neighbors as \(v\), leaving the other neighbors counted in \(k\). Let \(R\) denote the remainder rooted at \(v\) after removing \(u\) and its \(k\) pendent leaves; write \(f=f_R\), \(r=f_2/f_1\).

**Case \(k=1\).** Here \(T\) extends \(R\) by a two-edge path at \(v\). Cayley–Hamilton gives
\[
 Z(T)=\langle f,p_2\rangle_w
 =(\operatorname{tr}M) Z(R+\text{one leaf at }v)+(-\det M)Z(R).
\]
The same linear identity holds for paths with the corresponding orders, and both coefficients are strictly positive. At least one of \(R,R+\text{one leaf at }v\) is a nonpath: if \(R\) were a path and \(v\) its end, \(T\) would be a path. Thus induction gives \(Z(T)>Z(P_n)\), a contradiction.

**Case \(k\ge2\) and \(g(r)\ge1\).** Replace the rooted pendant \(k\)-leaf star by an endpoint-rooted path of the same size, keeping its link to \(v\). The uncontracted partition change “before minus after” is \(\langle M f,S\rangle_w\), with \(S=d^{\odot k}-p_k\). The star inequality gives \(\langle\mathbf1,S\rangle_w\ge0\), and \(S_2>0\): \(p_j(1)\le d_1 d_2^{j-1}<d_2^j\) for \(j\ge1\), and row 2 has positive access to state 1. Therefore \(\langle M f,S\rangle_w\ge0\) by \((Mf)_2\ge(Mf)_1\), expanding as \((Mf)_1\langle\mathbf1,S\rangle_w+w_2((Mf)_2-(Mf)_1)S_2\). This comparison is strict if the new tree is a path, because then \(R\) was endpoint-rooted and \(M f=p_{\ell+1}\) has strictly larger second entry. If the new tree is not a path, its Wiener index strictly increased: within the replaced piece the path sum exceeds the star sum by \(k(k-1)(k-2)/6\), and the sum of distances from the attachment root increases from \(k\) to \(k(k+1)/2\), with a nonempty exterior. In either case minimality or the choice of Wiener index is contradicted.

**Case \(k\ge2\) and \(g(r)<1\).** Thus \(r>r_*\) and \(v\) has at least one child in \(R\). Write \(R_1,\ldots,R_s\) for its branches rooted at their vertices adjacent to \(v\), and \(m_i=M f_{R_i}\), ratio \(r_i=(m_i)_2/(m_i)_1\). Their product satisfies \(\prod r_i=r>r_*>1\). Pick \(r_1>1\), and set \(r'=\prod_{i\ge2}r_i\).

* If \(s\ge2\) and \(r'\ge1\), move branch \(R_1\) from \(v\) to a chosen leaf \(u_0\) of \(u\). Use (1) on the connector \(v-u-u_0\), with \(X=\prod_{i\ge2}m_i\), \(Y=m_1\), \(V=\mathbf1\), and the retained \(k-1\) leaves at the middle \(u\). Both differences in (1) are nonnegative. The new tree is still nonpath because \(u\) retains degree \(k+1\ge3\). Its Wiener index increases by \(2|R_1|\sum_{i\ge2}|R_i|\): distances from \(R_1\) to \(v,u_0\) exchange, distances to the central decoration are unchanged, and to all other \(v\)-branches increase by 2. Thus either global minimality or the choice of Wiener index fails.

* Otherwise \(r'\le1\) (empty product is 1), so \(r_1>r_*>D\). Since \(r_1=g((f_{R_1})_2/(f_{R_1})_1)\) and \(g\) is decreasing with \(g(1)=D\), the quotient \((f_{R_1})_2/(f_{R_1})_1<1\). Retain one leaf at \(u\) and move the other \(k-1\) leaves to the root \(v_1\) of \(R_1\). The symmetric connector is now \(u-v-v_1\), with other branches of \(v\) as unchanged middle decoration, \(X=d\), \(Y=d^{\odot(k-1)}\), and \(V=f_{R_1}\). In (1), \(Y_2-Y_1>0\) and \(d_2 V_1-d_1 V_2>0\). Thus the move strictly decreases \(Z\), contradicting global minimality.

This exhausts the possibilities and completes induction.

For replay of the surgeries, name the \(k\) pendent neighbors of \(u\) as \(u_0,\ldots,u_{k-1}\), and let \(v_i\) be the root of \(R_i\). All edges not explicitly changed are retained.
 
| Step | Edges removed | Edges added | Symmetric connector or progress |
|---|---|---|---|
| Pendant-star replacement (case 2) | \(uu_i,\ 1\le i<k\) | \(u_{i-1}u_i,\ 1\le i<k\) | \(vu\) and \(uu_0\) retained; new attachment path starts at \(u\) |
| One branch moved (first case 3 step) | \(vv_1\) | \(u_0v_1\) | \(v-u-u_0\), middle \(u\) retains \(u_1,\ldots,u_{k-1}\); new degree of \(u\) remains \(k+1\) |
| All but one leaf moved (second case 3 step) | \(uu_i,\ 1\le i<k\) | \(v_1u_i,\ 1\le i<k\) | \(u-v-v_1\), middle \(v\) retains \(R_2,\ldots,R_s\); only the leaf \(u_0\) stays at \(u\) |

Each move reattaches previously disjoint pendant pieces by one edge each, hence yields a tree on the same vertices. The choice of maximal Wiener index is made **only among globally minimizing nonpaths**. Thus a strict decrease contradicts minimization regardless of Wiener index, while an equality case is excluded only when the new tree is a nonpath of larger Wiener index. The analysis above expressly distinguishes these possibilities.

## 3. Exact target scope and sources

A bouquet of \(\ell\) cliques of order \(a\) sharing one vertex has two equitable classes: the common vertex and the other \(\ell(a-1)\) vertices. Its row counts are \(\left(\begin{smallmatrix}0&\ell(a-1)\\ 1&a-2\end{smallmatrix}\right)\), nonregular with positive trace when \(a\ge3,\ell\ge2\). Problem 6.5 asks for which \(a\ge3,\ell\ge2\), if any, \(H(a,1,\ell)\) is Hoffman–London, with no exception or change of target convention in its statement; §4.2 defines these as ordinary loopless clique bouquets. Hence **all** of its stated bouquets are Hoffman–London, in fact strongly so. The stars \(a=2\) were already known to be Hoffman–London without uniqueness, and regular degenerate cases were also known.

A complete multipartite target with exactly two distinct sizes has an equitable partition by part size, with class sizes \(ka,\ell b\) and normalized symmetric interactions \(B_{11}=1-1/k,\ B_{22}=1-1/\ell,\ B_{12}=1\). The weighted row sums are \(ka+\ell b-a\) and \(ka+\ell b-b\). Thus arbitrary multiplicity \(k,\ell\) is in scope, with strictness if at least one multiplicity exceeds one; for \(k=\ell=1\) this is the known bipartite regime. The unequal multiplicities are new relative to the equal-diagonal parity-compound proof in hoffman-london-ising-parity.md, worth preserving for its independent odd-component stochastic theorem but not another placement of the binary problem.

The local geometry in §2 adapts [Weibel 2026, negative-parameter part of Lemma 1.5](https://www.normalesup.org/~jweibel/pdf/julien_weibel_ergodic_theorem.pdf#page=13), which proves the distinct **second-moment** result, minimization of the Hosoya–Wiener polynomial and the variance of a reversible broadcast empirical mean. For the nonlinear partition function, Cayley–Hamilton replaces that variance's additive one/two-leaf alternative; the ratio threshold and decorated symmetric two-end determinant replace pair-distance summations. [Galvin et al., §4.2 and Problem 6.5](https://arxiv.org/html/2512.23828v1#S6) explicitly leave the bouquet subclass open and explain why it fails their increasing-columns condition. Targeted searches as of 17 December located no earlier all-two-state or bouquet theorem. This is provisional, not verified priority. See [Csikvári–Lin 2014, Problem 7.2 in the arXiv numbering](https://arxiv.org/abs/1307.6721) for the broad older classification question, which is not resolved.
