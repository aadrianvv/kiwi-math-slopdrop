# The Teufl–Wagner rooted-forest path–cycle identity

December 18, 2026. This is a short deduction of the exact coefficient formula in [Teufl–Wagner, FPSAC 2009, Conjecture 3, p. 848](https://dmtcs.episciences.org/articles/2699/download#page=2) from classical determinant identities. The authors prove the three-root case and, in Remark 2 of the published version, report verifying four and five roots. The grounded-inverse and bordered-distance ingredients are classical; see [Van Mieghem–Devriendt–Cetinay (2017), Theorem 3](https://link.aps.org/pdf/10.1103/PhysRevE.96.032311#page=7) for the effective-resistance Cayley–Menger determinant on the full vertex set, and [Devriendt (2022), Theorem 2 and §3](https://arxiv.org/pdf/2010.04521#page=13) for Fiedler's bordered inverse and the Schur-complement reduction. Together with the matrix-tree theorem those earlier results already imply the determinant form below. No exact explicit all-root path–cycle coefficient expansion was located in the checked sources. The adjacent inverse conductance question (Conjecture 4) is already a direct consequence of the classical reconstruction and is not a new result here.

Let \(L\) be the weighted Laplacian of a finite undirected graph, \(f(R)=\det L[V\setminus R,V\setminus R]\), and \(\tau=f(\{v\})\) the weighted spanning-tree sum. For every set \(R\) of \(k\ge2\) vertices,
\[
 f(R)\tau^{k-2}
 =\sum_B\left(\prod_{C\in\operatorname{comp}(B)}\beta(C)\right)
       \prod_{\{v,w\}\in E(B)} f(\{v,w\}),
\]
where \(B\) is on \(R\) with \(k-1\) edges and each component is a path (possibly isolated) or a cycle (including a doubled edge). The component coefficients are the printed ones: \(2^{1-\ell}\) for a path of positive length \(\ell\); \(1\) for an isolated vertex; \(-2^{1-\ell}\) for a cycle of \(\ell\ge3\) edges; and \(-1/4\) for a doubled edge. The product treats the doubled edge as two factors.

**Grounded inverse.** It suffices first to work on a complete graph with strictly positive conductances, and then extend the polynomial identity in the edge variables by evaluation. Choose \(r_0\in R\), \(U=R\setminus\{r_0\}\). Let \(G\) be the inverse of the grounded Laplacian \(L[V\setminus\{r_0\},V\setminus\{r_0\}]\) and extend it by a zero row and column at \(r_0\). The principal-minor inverse identity gives \(f(R)/\tau=\det G[U,U]\). For unit current from \(i\) to \(j\), the grounded solution is \(G(e_i-e_j)\), so the effective resistance \(d_{ij}=G_{ii}+G_{jj}-2G_{ij}\) (also for \(i\) or \(j\) equal to \(r_0\)). In particular \(G_{ij}=(d_{ir_0}+d_{jr_0}-d_{ij})/2\). By the two-root resistance formula, \(d_{ij}=f(\{i,j\})/\tau\) for \(i\ne j\).

For the bordered matrix \(C\) on a new symbol \(*\) and \(R\), let \(C_{**}=0,\ C_{*i}=C_{i*}=1,\ C_{ij}=d_{ij}\). Subtract the \(r_0\)-row from each row indexed by \(U\), then likewise for columns. In the order \(*,r_0,U\), the transformed matrix is
\[
 \begin{pmatrix}
 0&1&0\\
 1&0&d_{r_0,U}\\
 0&d_{U,r_0}&-2G[U,U]
 \end{pmatrix}.
\]
Expansion along the star row and then column gives \(\det C=(-1)^k2^{k-1}f(R)/\tau\).

**Cycle expansion.** Drop identically zero permutations in the Leibniz sum because the diagonal is zero. In each remaining permutation the star lies in a cycle of length at least two. Removing the star and its two incident steps leaves an undirected path, possibly an isolated vertex. All other cycles remain, with a transposition giving a doubled edge. Thus the resulting graph is a term \(B\) in the statement, and conversely each such \(B\) has exactly one path component, by its edge count, so every term is obtained in this way. A positive-length path has two orientations, an isolated vertex one; cycles of length at least three likewise have two choices, and doubled edges one. For \(q\) nonstar cycles the permutation sign is \((-1)^{(k+1)-(q+1)}=(-1)^{k-q}\). The normalized determinant \((-1)^k2^{-(k-1)}\det C\) therefore puts a minus sign on each nonstar cycle and one factor \(1/2\) per edge, multiplied by the noted orientation multiplicities. This is exactly \(\prod_C\beta(C)\). Finally every term has \(k-1\) distance factors, so substituting \(d_{ij}=f(\{i,j\})/\tau\) and multiplying by \(\tau^{k-1}\) proves the formula.

All expressions in the asserted formula are polynomials in the entries of the edge conductance list on the complete graph. Equality on the open positive orthant establishes equality identically, so assigning zero weights gives arbitrary missing edges, including disconnected graphs. Parallel edges aggregate in \(L\) and in the tree sums. The same proof yields the cleared integral polynomial identity over any commutative ring after multiplying both sides by \(2^{k-1}\); the coefficient identity as written uses division by 2.
