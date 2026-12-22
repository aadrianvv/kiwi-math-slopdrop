# Independent joint neighbor laws and one-sided bipartite counts in projective norm graphs

Research companion, 17 December 2026. Uses the universal all-characteristic symmetric monodromy of the companion *Factorial bicliques and the common-neighbor law in projective norm graphs*, §§1–5. All graphs below are simple, with the norm loops deleted. Put \(d=t-1\ge3\), \(D=d!\), \(F=\mathbb F_q\), \(K=\mathbb F_{q^d}\), and \(n_q=q^d(q-1)\).

**Theorem 1 (joint law).** Fix \(\ell\ge t\), and sample an ordered tuple of \(\ell\) distinct vertices of \(\mathrm{NG}(q,t)\) uniformly. For each \(t\)-subset \(S\) of the label indices, let \(Z_S\) be their number of common neighbors. The joint law of \((Z_S)_S\) converges, uniformly over prime powers and with total variation error \(O_{t,\ell}(q^{-1/2})\), to **independent** copies of the number of fixed points of a uniform permutation on \(D\) letters. In particular, independence here holds even for highly overlapping \(S\).

**Theorem 2 (bipartite counts).** Fix a finite simple bipartite graph \(H=(L,R,E)\) in which the degrees of all vertices in \(R\) are at most \(t\). If more than \(D\) vertices of \(R\) have the same \(t\)-element neighborhood in \(L\), there are no embeddings. Otherwise the number of labeled embeddings in \(\mathrm{NG}(q,t)\) equals
\[
  q^{t|V(H)|-|E(H)|}\bigl(1+O_{t,H}(q^{-1/2})\bigr)
\]
uniformly over prime powers. This does not claim arbitrary \(t\)-degenerate graph quasirandomness; the bounded degrees are all on one side of a fixed bipartition.

## 1. Distinct branch hypersurfaces of overlapping subset covers

First work over an algebraically closed field of arbitrary characteristic. Use a raw row parameter block \((\ell_{ij})_{j=1}^d,\alpha_i\) per left index \(i\), with each binary linear form \(\ell_{ij}\ne0\), all roots distinct within a column across the left indices, and all raw \(\alpha_i\ne0\). For a \(t\)-subset \(S\), the finite cover records \(u\in(\mathbb P^1)^d\) satisfying
\[
   [(\prod_j\ell_{ij}(u_j))_{i\in S}]=[(\alpha_i)_{i\in S}].
   \tag{1}
\]
In the independent parameters of just those rows, the additional unnormalized common target scale is a free multiplicative parameter on top of the main manuscript's cover, and does not change the geometric monodromy. Adding other rows gives a purely transcendental extension of the base function field; the distinctness conditions only remove a proper closed subset of parameter space. Thus on the large base each single \(S\)-cover still has geometric monodromy \(S_D\).

In its own row space, the branch locus of (1) is an irreducible hypersurface. Here is the additional verification beyond the main manuscript. On the single-root incidence the factors all have nonzero evaluations, and over a chart \(u\) the free parameters are these evaluation scales and the slopes \(x_{ij}\), with columnwise-distinct slopes. Ramification is the determinant-zero equation for the \(d\times d\) matrix of row differences \(x_i-x_{i_0}\). Before the distinctness inequalities this is the (irreducible) ordinary any-characteristic rank-\(\le d-1\) variety, parametrized by products of \(d\times(d-1)\) and \((d-1)\times d\) matrices. Its intersection with the distinctness open is nonempty (e.g. generic points on the non-coordinate affine hyperplane used for the fold). The incidence is locally over \(u\) a product with this irreducible hypersurface and the free scales, including the raw common target scale. These descriptions give a single irreducible ramification divisor, since the \(u\)-charts cover \((\mathbb P^1)^d\) and overlap with the same dense irreducible fiber. Its closed image under the finite map is therefore an irreducible branch hypersurface. By the main proof a dense set of branch values has precisely one ramified point of length two and allows a single transposition by a separable transverse trait, including in characteristic two.

The closure of this branch hypersurface in the independent raw **affine** row space is irreducible of codimension one, so is cut by an irreducible polynomial. The symmetry permuting its \(t\) row blocks preserves this closure, since (1) just reorders rows and target coordinates together. Hence the polynomial is preserved up to a nonzero scalar. As a nonconstant polynomial, it involves a variable of at least one row block, and by symmetry it involves variables of every row block. For two distinct index subsets \(S,T\), choose \(i\in S\setminus T\). The defining polynomial for \(S\)'s branch closure after adjoining the other row variables still depends on block \(i\); the defining polynomial for \(T\)'s does not. These remain irreducible polynomials on adjoining independent variables, so the branch hypersurfaces are distinct. Restricting to the large-base open does not remove either entire divisor, since the additional rows can be freely chosen with all cross-row roots distinct.

## 2. Product monodromy and uniform mixed factorial moments

Take any finite family of distinct \(t\)-subsets of \([\ell]\). On the common finite-étale locus its joint geometric monodromy is a subgroup of \(\prod_S S_D\), surjecting onto each factor. For any \(S\), choose a good simple branch value of the \(S\)-cover outside the other branch hypersurfaces. On the transverse trait realizing the single transposition for \(S\), all other covers are étale at the closed point, so their local sheets are trivial over the completed trait with algebraically closed residue field. Thus the joint group contains a transposition supported solely in factor \(S\). Conjugating by the surjection onto \(S_D\) gives that whole factor. Doing this for each \(S\) gives the full direct product. This reasoning uses raw coefficients and raw target coordinates in each row; no specialization at fixed coefficients and no arithmetic-independence hypothesis is needed.

For any exponents \(0\le k_S\le D\), independently order \(k_S\) distinct sheets of the \(S\)-cover. The product monodromy is transitive on the resulting multilist, so its ordered cover has a geometrically irreducible open stratum. The explicit finite-field descent uses one block \(a_i,b_i\in K\) and \(\alpha_i\in F^\times\) per left index. Each chosen \(S\)-sheet has a finite \(y\in K\) satisfying
\[
   \alpha_{i_0}N(a_i y+b_i)=\alpha_i N(a_{i_0}y+b_{i_0})\quad(i\in S),\qquad
   N(a_{i_0}y+b_{i_0})\ne0,
   \tag{2}
\]
where \(i_0\) is any fixed index of \(S\). Its right scalar is \(N(a_{i_0}y+b_{i_0})/\alpha_{i_0}\). Require left first coordinates \(b_i/a_i\) distinct and \(a_i\in K^\times\), distinct \(y\)'s **within each \(S\)-list**, and no coincidence of that chosen right vertex with a left vertex belonging to \(S\) (simple-graph convention). Reuse of right vertices across different \(S\)-lists is allowed in this moment computation. At geometric generic parameters the exclusions are open and do not remove the cover: finite coordinates and avoidance of specified left first coordinates follow from finiteness of the single cover, and within-list inequalities follow from the ordered-sheet open and the pair-incidence calculation. Frobenius permutes the coordinates and coefficient columns simultaneously as in the main manuscript, including for lists with overlapping left subsets.

The total ordered incidence (2) has one geometrically irreducible top-dimensional component of dimension \((2d+1)\ell\); all outside the generic étale stratum have smaller dimension by quasi-finiteness of the product of the projective covers. As in the main manuscript, all constraints are of bounded complexity in \(F\)-basis coordinates of \(K\), so Lang–Weil gives \(q^{(2d+1)\ell}(1+O_{t,\ell}(q^{-1/2}))\) points. This also covers the vacuous empty list by counting base points directly. The constant can be uniform over the finitely many exponents \(k_S\).

For every prescribed ordered left tuple \((x_i,A_i)\) with distinct first coordinates, the norm parametrization has exactly \((q^d-1)^\ell\) lifts: choose each \(a_i\in K^\times\) freely, set \(b_i=a_i x_i\), and set \(\alpha_i=A_i N(a_i)\). The right vertices then are exactly its required neighbors and introduce no further multiplicity. After division, for all ordered distinct left tuples the normalized mixed factorial moments satisfy
\[
  \mathbb E\prod_S (Z_S)_{k_S}
       =1+O_{t,\ell}(q^{-1/2}).
   \tag{3}
\]
Indeed the neglected left tuples with repeated first coordinates are only \(O_{t,\ell}(q^{-d})\) of all tuples, and each factor is bounded in terms of \(t\): a \(t\)-subset with repeated first coordinates has no common neighbor, and otherwise the degree-\(D\) bound applies. Equation (3) is the mixed factorial moment array of independent uniform-permutation fixed point counts, up to its vanishing error. The square triangular factorial moment transform on \(\{0,\ldots,D\}\) is invertible; its tensor power for the finitely many \(S\)'s is invertible as well. Hence all joint probabilities, and the total variation distance, have error \(O_{t,\ell}(q^{-1/2})\).

## 3. Subcritical neighborhood sizes: uniform upper and two elementary moments

For every fixed \(0\le r<t\), every \(r\)-tuple of distinct left vertices has at most \(C_{t,r}q^{t-r}\) common neighbors. For \(r=0,1\) the statement is immediate. If two first coordinates agree, the common neighborhood is empty for \(r\ge2\). Otherwise use the \(r\) distinct product sections \(F_i\) in \((\mathbb P^1)^d\). Their common zero locus has dimension \(d-r\): each row must vanish in a different column, so it is the finite union of the corresponding coordinate subspaces. The projective equations \(F_i-\beta_i F_0=0\) (relative target coefficients \(\beta_i\)) determine the candidate fiber. Each positive-dimensional irreducible component not contained in the common zero locus meets \(F_0=0\) in a divisor, because \(F_0\) is a section of the ample line bundle \(\mathcal O(1,\ldots,1)\) and not identically zero on that component; otherwise it trivializes an ample bundle on a positive-dimensional projective variety. That divisor lies in the common zero locus. Hence each candidate component has dimension at most \(d-r+1=t-r\); zero-dimensional components satisfy the same bound. Over the affine finite-coordinate chart the norm equations have bounded complexity and give the uniform \(O(q^{t-r})\) count. This upper bound uses no genericity beyond distinct left first coordinates.

For a random ordered distinct \(r\)-tuple, let \(Z_r\) denote the codegree. The following concentration is a direct consequence of known two-vertex geometry, not a new pair codegree theorem. Every vertex has degree \(q^d+O(1)\). If \(v=(v_0,a)\), \(w=(w_0,b)\), \(v_0\ne w_0\), their common neighbors correspond to
\[
   N\!\left(\frac{x+v_0}{x+w_0}\right)=a/b .
\]
The map \(x\mapsto(x+v_0)/(x+w_0)\) carries finite \(x\ne-w_0\) bijectively to \(K\setminus\{1\}\). The target norm is nonzero, its fiber in \(K^\times\) has \((q^d-1)/(q-1)\) elements, at most one is excluded by \(1\), and at most two further candidates are removed by simple-graph no-loop rules. The right scalar is determined by \(x\). Thus a distinct-first pair has codegree \(q^{d-1}(1+O_t(q^{-1}))\); a same-first pair of distinct vertices has zero. For two ordered uniformly distinct vertices the latter exception has probability \(O(q^{-d})\).

Double counting the first two falling factorial moments over ordered distinct left \(r\)-tuples gives
\[
 (n_q)_r\,\mathbb E Z_r=\sum_y(\deg y)_r,\qquad
 (n_q)_r\,\mathbb E (Z_r)_2=\sum_{y\ne z} (|N(y)\cap N(z)|)_r .
\]
Consequently for \(1\le r<t\),
\[
 \mathbb E Z_r=q^{t-r}(1+O_t(1/q)),\qquad
 \mathbb E (Z_r)_2=q^{2(t-r)}(1+O_t(1/q)),
\]
and \(\mathbb E|Z_r/q^{t-r}-1|^2=O_t(1/q)\). This is precisely the all-but-\(o(1)\) typical codegree of [Bayer–Mészáros–Rónyai–Szabó, Conjecture 2](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/subgraphs-of-the-projective-norm-graph/0E40F7783A6A1E41E4D7285DCEDB6DDB#sec4): for example relative error \(q^{-1/4}\) holds off a fraction \(O_t(q^{-1/2})\). Their loop convention changes the count by at most \(r\), negligible here. For \(r=0\) the count is \(n_q=q^t(1+O(1/q))\) deterministically.

## 4. Count the bipartite embeddings

Let \(\ell=|L|\) and first choose the images of \(L\) as an ordered uniform injective tuple. Each right vertex of degree \(t\) has some \(t\)-subset \(S\) as neighborhood. Let its group size at neighborhood \(S\) be \(k_S\). If \(k_S>D\) an embedding is impossible by the main degree bound. Assume otherwise, and put \(W=\prod_S(Z_S)_{k_S}\); it is bounded by a constant depending only on \(t,H\), with \(\mathbb E W=1+O_{t,H}(q^{-1/2})\) by (3).

Except for a fraction \(O_{t,H}(q^{-1})\) of choices of \(L\), all these ordered \(t\)-degree choices are automatically disjoint across different groups and avoid all left vertices. To see the first assertion, a common eligible right vertex for distinct \(S,T\) belongs to the common neighborhood of \(S\cup T\), which has at least \(t+1\) elements. The elementary **first** moment identity just used, valid for any fixed size \(r\), bounds its expected common neighborhood by \(O_{t,r}(q^{t-r})=O(q^{-1})\); union over the fixed pairs of groups. For avoidance of a left vertex \(v_i\) with \(i\notin S\), condition on \(v_i\); the chance all images in \(S\) are its neighbors is \((\deg v_i)_t/(n_q-1)_t=O_t(q^{-t})\). For \(i\in S\) this common neighbor is already forbidden by no loops. These bounds do not use an unconditioned genericity assertion on selected right tuples.

Choose the degree-\(t\) right vertices first. For each remaining right vertex \(v\) of degree \(r_v<t\), the number of available choices is between \(\max\{0,Z_{S_v}-|V(H)|\}\) and \(Z_{S_v}\), uniformly in preceding choices, since the only further restriction is injectivity. The normalized \(Z_{S_v}/q^{t-r_v}\) are uniformly bounded by §3, each has mean absolute deviation from 1 of \(O_{t,H}(q^{-1/2})\), and the exclusions change its normalization by \(O_{t,H}(q^{-1})\). A telescoping expansion of the bounded product therefore shows that the expectation of the normalized number of extensions differs from \(\mathbb E W\) by \(O_{t,H}(q^{-1/2})\), including the \(O(q^{-1})\) exceptional left tuples (on them the same uniform product bounds apply). No independence between different subcritical neighborhood sizes is needed. Multiplying back the scale
\[
 (n_q)_\ell \prod_{v\in R:r_v<t} q^{t-r_v}
       =q^{t|V(H)|-|E(H)|}(1+O_H(1/q))
\]
proves Theorem 2. Empty sides and isolated vertices follow with the same count conventions.

This extends the individual biclique case of the main manuscript and the earlier \(3\)-degeneracy quasirandomness in a different, one-sided bipartite direction. Its new input is separation of the branch hypersurfaces for overlapping sets of left rows. The elementary Conjecture 2 calculation itself uses previously known two-vertex codegrees. A targeted search found no exact joint independent fixed-point law or the above full bipartite count; no certified priority is asserted.
