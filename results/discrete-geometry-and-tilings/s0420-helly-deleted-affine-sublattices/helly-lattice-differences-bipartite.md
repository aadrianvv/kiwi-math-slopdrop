# Removing k affine sublattices: a sharp-in-dimension Helly bound

17 December 2026. Research draft, independently proof-checked. Let \(d,k\ge1\), and let \(L_i=t_i+M_i\subset\mathbb Z^d\) be affine sublattices: \(t_i\in\mathbb Z^d\), \(M_i\) any subgroup of \(\mathbb Z^d\), possibly lower rank or zero. Write \(S=\mathbb Z^d\setminus\bigcup_{i=1}^k L_i\). If \(S=\varnothing\), use \(h(S)=1\) for the nonempty finite family convention; all inequalities below hold trivially. No distinctness, independence or common index is assumed.

**Theorem.** Always \(h(S)\le 2^{d+k}\). For each fixed \(k\), the supremum over the choice of the \(L_i\), divided by \(2^{d+k}\), tends to 1 as \(d\to\infty\); this already holds for full-rank sublattices through the origin. For \(k=1\) the exact supremum is \(2^{d+1}-2\) in every dimension \(d\ge1\), again attained by full-rank sublattices. The exact supremum for a general finite pair \((d,k)\), \(k\ge2\), is not asserted.

## 1. Empty vertex polytopes

For discrete \(S\) (finite in every bounded region) the Helly number is the maximum/supremum of \(|V|\) over finite sets \(V\subset S\) in convex position with \(\operatorname{conv}(V)\cap S=V\). Here empty means no **nonvertex** \(S\)-point, whether in the relative interior or on the boundary.

For completeness, the lower bound from such a \(V\) comes from the family of hulls deleting one point each: the full intersection contains no \(S\)-point, and any proper subfamily retains a point. For the converse, take a minimally \(S\)-infeasible finite family of \(m\) convex sets and, for each member \(i\), a witness \(u_i\in S\) satisfying every other member. The witnesses are distinct and \(U=\{u_i\}\) satisfies
\[
 S\cap \bigcap_{u\in U}\operatorname{conv}(U\setminus\{u\})=\varnothing,\tag{1}
\]
since each deletion hull is inside the corresponding convex set. Among all size-\(m\) sets with (1) inside the original hull, choose one whose hull has the fewest \(S\)-points; finiteness makes this possible. All points of \(U\) are vertices (a nonvertex \(u\in U\) would belong to every deletion hull). Suppose there is a nonvertex extra \(z\in S\cap\operatorname{conv}U\). Choose it so that
\[
 q(z)=\#\{u\in U:z\notin\operatorname{conv}(U\setminus\{u\})\}
\]
is as small as possible among extras. By (1), \(q(z)>0\). Pick a \(u_0\) counted by \(q(z)\) and replace it with \(z\), obtaining \(W\). Its hull is strictly smaller (the extreme point \(u_0\) is lost). If \(r\in S\) belonged to every deletion hull of \(W\), it would belong to \(\operatorname{conv}(U\setminus\{u_0\})\) by deleting \(z\). For each \(u\ne u_0\) whose deletion hull of \(U\) contains \(z\), deleting \(u\) from \(W\) places \(r\) in that old deletion hull as well. Thus \(q(r)\le q(z)-1\); (1) gives \(q(r)>0\). Also \(r\notin U\): \(u_0\) is lost, and each retained \(u\) is excluded by its own deletion from \(W\), because \(u\) was extreme in \(\operatorname{conv}U\). This contradicts the choice of \(z\). Hence \(W\) still satisfies (1), contradicting minimality of the hull, so no extra \(z\) exists. This is the finite minimal-hull form of the standard Hoffman/Averkov reduction.

## 2. The midpoint graphs are bipartite, not only triangle-free

Take an \(S\)-empty vertex set \(V\). In one parity class in \(\mathbb Z^d/2\mathbb Z^d\), express its points as \(x_0+2a\), where \(a\in\mathbb Z^d\) and \(x_0\) is any fixed representative. For each \(i\) use the quotient abelian group \(G_i=\mathbb Z^d/M_i\) and let \(s_i\) denote the image of \(t_i-x_0\). The midpoint of \(x_0+2a,x_0+2b\) belongs to \(L_i\) exactly when
\[
 [a]+[b]=s_i \quad\text{in }G_i.
\]
No participating residue \([a]\) is fixed by the involution \(g\mapsto s_i-g\): a fixed residue would put the allowed vertex \(x_0+2a\) itself in \(L_i\). Thus the graph of pairs whose midpoint is in \(L_i\) is a union of disjoint complete bipartite graphs between paired residue classes, with isolated vertices allowed. This argument works for infinite quotients and for affine, overlapping or duplicate sublattices. Independently two-color each such graph by one bit, choosing either orientation for each orbit of the involution.

The midpoint of any two distinct vertices in this parity class is integral and a **nonvertex** of \(\operatorname{conv}V\); hence it is in at least one \(L_i\). The bit strings of the two vertices therefore differ in at least one position. Each parity class has at most \(2^k\) vertices, and there are \(2^d\) classes. This proves the upper bound.

## 3. Matching leading bound and the exact one-sublattice result

For \(r\ge1\) put \(Q_r=[0,1]^r\) and \(P_r=\operatorname{conv}(Q_r\cup -Q_r)\). Its lattice points are exactly the two signed sets of binary lattice points. Indeed \(P_r\subset[-1,1]^r\), and obtaining a coordinate \(+1\) in a convex combination forces all positive-weight summands into \(Q_r\); mixed signs \(+1,-1\) are thus impossible. For each nonzero binary vector \(v\), maximize a functional with coefficient 1 on its support and \(-\varepsilon\) off its support, \(0<\varepsilon<1/r\). The unique maximum on \(Q_r\) is at \(v\), with value at least 1, whereas the maximum on \(-Q_r\) is below 1. Reflection handles \(-v\). The origin is not extreme since \(\pm e_i\) are present. Therefore \(P_r\) has \(2^{r+1}-2\) vertices and exactly one other lattice point, the origin. This \(P_r\) is the known one-interior-point witness in the integer quantitative Helly literature, e.g. Lemma 13 of [arXiv:1602.07839](https://arxiv.org/abs/1602.07839).

For \(d\ge k\), split the coordinates into blocks of dimensions \(d_1,\ldots,d_k\ge1\) summing to \(d\) and take \(L_i\) to require that all coordinates in block \(i\) be even (no condition on other blocks). These are distinct full-rank sublattices. Then \(\prod_i P_{d_i}\) is an \(S\)-empty vertex polytope: a lattice point in it is allowed if and only if each block is one of the nonzero vertices, and exactly those tuples are the product's vertices. Hence the supremum is at least
\[
 \prod_i(2^{d_i+1}-2)=2^{d+k}\prod_i(1-2^{-d_i}).
\]
Balanced dimensions prove the claimed limit, and more generally the ratio tends to 1 along any sequence with \(k\,2^{-\lfloor d/k\rfloor}\to0\).

For \(k=1\), let \(P\) be any \(S\)-empty vertex polytope. If \(P\cap L_1=\varnothing\), each doubled parity would have an integral forbidden midpoint in \(P\), impossible, so \(P\) has at most \(2^d\) vertices. Otherwise pick \(z\in P\cap L_1\). No vertex \(x\) can have its parity: their integral midpoint would be nonextreme and hence in \(L_1\), giving \(x=2((x+z)/2)-z\in L_1\), a contradiction for an affine coset as well as a subgroup. This removes at least one parity class from the two-per-class bound in §2. Therefore \(|\operatorname{vert}P|\le2^{d+1}-2\) (also valid for \(d=1\) in the first case). The block witness above with one block attains it. This is an exact *universal maximum*, not an equality assertion for every removed coset (for example the complement of an index-two subgroup is a single full lattice coset with Helly number \(2^d\)).

There is a structural equality observation: for \(d\ge2\), any witness polytope attaining \(2^{d+1}-2\) has exactly one deleted lattice point \(z\) and is centrally symmetric about it. Indeed all but one parity occur twice among allowed vertices, so the deleted points lie in the single missing parity. If two deleted points were in \(P\), the first primitive lattice step along their segment would be another lattice point of \(P\) not in that same parity. As a nonvertex it would have to be deleted, a contradiction. Each of the doubled vertex classes uses the unique deleted \(z\) as the midpoint, proving symmetry.

## 4. Prior scope and quantitative corollary

[De Loera, La Haye, Oliveros and Roldán-Pensado, Helly numbers of algebraic subsets of \(\mathbb R^d\) and an extension of Doignon's theorem](https://arxiv.org/abs/1508.02380), Theorems 1.2 and 1.4 in the linked version, proved the sharp \(d=2\), one-sublattice upper of 6, and the general universal upper \((R_k(3)-1)2^d\), using the same parity and midpoint setup but controlling only monochromatic triangles. The final journal author manuscript still uses the Ramsey number in §4.2. The distinction here is full bipartiteness of each midpoint-color graph, and the matching leading constant plus the exact universal single-sublattice extension. Neither the midpoint reduction nor the punctured-cube building block is new; the block product can also be viewed through the standard product lower bound for discrete Helly numbers (their Theorem 2.6). Targeted primary and benchmark repository searches did not locate the stated general sharp leading bound. This is not a claim that no independent proof exists.

One immediate same-result corollary, not a separate new quantitative method: Theorem 3 of Averkov et al., [*Tight bounds on discrete quantitative Helly numbers*](https://arxiv.org/abs/1602.07839), gives for \(p\) prescribed common \(S\)-points the bound
\[
 c(S,p)\le \lfloor(p+1)/2\rfloor(h(S)-2)+h(S).
\]
Inserting the improvement above gives an explicit bound at most \(\lfloor(p+1)/2\rfloor(2^{d+k}-2)+2^{d+k}\). It is uniform in all positions and indices of the deleted cosets, not a claim of optimal dependence on \(p\). [De Loera, La Haye, Rolnick and Soberón](https://arxiv.org/abs/1603.05525), Theorem 1.6, give a different bound for the quantitative threshold on differences of lattices.
