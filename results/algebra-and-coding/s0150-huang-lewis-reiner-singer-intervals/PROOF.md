# Classification of Singer absolute-order intervals

Let \(n\ge3\), \(q=p^f\), and \(\nu=(q^n-1)/(q-1)\). The absolute-order intervals \([1,c]\) below Singer cycles \(c\in\mathrm{GL}_n(\mathbf F_q)\) have exactly
\[
  \frac{\varphi(\nu)}{2nf}
\]
isomorphism types. They are isomorphic for \(c,c'\) **if and only if** their projective transformations are conjugate, up to inversion, by a projective semilinear map. Hence the abstract interval recovers the projective Singer transformation up to the unavoidable symmetries.

In particular the answer to [Huang–Lewis–Reiner, Question 6.4 (2015 preprint)](https://arxiv.org/pdf/1506.03332#page=21), [2017 journal version](https://www-users.cse.umn.edu/~reiner/Papers/absgl_journal.pdf#page=23), is negative already for \(\mathrm{GL}_3(\mathbf F_3)\), where the formula gives two types. The companion small matrix certificate verifies this case independently. The authors' Remark 6.5 distinguishes a Singer cycle from a regular elliptic **non-Singer** element, not two Singer cycles. Their Theorem 4.2 gives identical flag numbers throughout. In rank two the same theorem gives one type, with \(q^2-1\) proper elements all incomparable. No statement about all regular elliptic elements is made here.

## 1. The extreme-rank incidence graph

Write \(V=\mathbf F_q^n\) and use "point" and "hyperplane" for projective coordinates (vector dimensions \(1,n-1\)). A Singer cycle acts as multiplication by a primitive element of \(\mathbf F_{q^n}\), hence has no invariant proper nonzero subspace. Its action on the points is a single \(\nu\)-cycle, by transitive multiplication on \(\mathbf F_{q^n}^{\times}/\mathbf F_q^\times\).

For \(\operatorname{Fix}(c)=0\), [Huang–Lewis–Reiner Proposition 5.2](https://www-users.cse.umn.edu/~reiner/Papers/absgl_journal.pdf#page=21) identifies the interval elements with pairs \((U,W)\) such that \(V=U\oplus W=cU\oplus W\), the rank is \(\dim U\), and the order is inclusion in \(U\) and reverse inclusion in \(W\). The order assertion follows by taking the three summands in their chain decomposition to be \(U,\ U'\cap W,\ W'\). For ranks \(1,n-1\) write
\[
 \text{rows }(u,b):u,cu\notin b,\qquad
 \text{columns }(a,v):v,c^{-1}v\notin a,
\]
where \(u,v\) are points and \(a,b\) hyperplanes. Their comparability graph is
\[
 (u,b)\sim(a,v) \quad\Longleftrightarrow\quad u\in a\text{ and }v\in b.        \tag{1}
\]
For \(n>3\) this selects comparable pairs, not covers. It is intrinsic to the ranked interval. The columns obey the same common-neighbor rules as the rows, by exchanging the two sides and interchanging coordinates to obtain the incidence graph for \(c^{-1}\).

## 2. Recovering the coordinate fibers

For \(q\ge3\), set \(B=(q^{n-2}-1)/(q-1)\) and \(A=(q^{n-1}-1)/(q-1)=qB+1\). Two distinct rows that differ in both coordinates share at most \(B^2\) column neighbors: one must choose a hyperplane through their distinct points and a point in the intersection of their distinct hyperplanes, giving \(B\) choices for each before imposing column validity. If they share the point \(u\), the two distinct hyperplanes allow \(B\) candidate points \(v\), all distinct from \(u,cu\) by row validity. For each, the \(A\) hyperplanes through \(u\) lose at most \(2B\) by excluding those through \(v\) or \(c^{-1}v\). If they share the hyperplane \(b\), the two distinct points allow \(B\) candidate hyperplanes \(a\). Each has \(a,ca\ne b\) by row validity, so at most \(2B\) of the \(A\) candidate points of \(b\) lie in \(a\cup ca\). Thus in either case the common-neighbor count is at least \(B(A-2B)>B^2\).

For \(q=2\), first take \(n\ge5\), and represent points by their unique nonzero vectors. For two distinct rows \((u,b),(u',b')\) write
\[
 L=\langle u,u'\rangle,\quad K=b\cap b',\quad \ell=\dim L,\quad k=\operatorname{codim}K,\quad T=c^{-1}.
\]
The shared columns can be counted as pairs \((a,v)\) in which \(a\) is a linear form vanishing on \(L\), \(v\in K\) and \(a(v)=a(Tv)=1\). The latter tests enforce that \(a,v\) are nonzero. Put
\[
 d_0=\dim(K\cap L),\qquad d_1=\dim(K\cap cL),\qquad
 d_3=\dim\bigl(K\cap(I+T)^{-1}L\bigr).
\]
If one of \(v,Tv\) is zero modulo \(L\), there are no forms. If they are nonzero and distinct modulo \(L\), there are \(2^{n-\ell-2}\); if they are equal and nonzero there are twice that many. Let \(d_2=\dim(K\cap L\cap cL)\). The number with both nonzero modulo \(L\) is \(2^{n-k}-2^{d_0}-2^{d_1}+2^{d_2}\); the number with equal nonzero residues is \(2^{d_3}-2^{d_2}\). Consequently the common-neighbor count is
\[
 2^{n-\ell-2}\bigl(2^{n-k}-2^{d_0}-2^{d_1}+2^{d_3}\bigr).                \tag{2}
\]
If both coordinates differ then \(\ell=k=2\), and \(d_3\le2\) since \(I+T\) is invertible. This gives the upper bound \(2^{n-4}(2^{n-2}+2)\). If the point is shared then \((\ell,k)=(1,2)\) and \(d_0=d_1=0\) by validity of the shared point; \(d_3\ge0\). If the hyperplane is shared then \((\ell,k)=(2,1)\) and \(d_0=d_1=1\), as both restrictions to \(L,cL\) are nonzero, and \(d_3\ge1\). In either shared-coordinate case the lower bound is \(2^{n-4}(2^{n-1}-2)\), strictly greater than the upper bound for both coordinates differing when \(n\ge5\).

On each of the two proper-rank sets, join a pair if its common-neighbor count is strictly above the corresponding upper threshold for both coordinates differing. We have shown this happens exactly when one coordinate agrees, in every case except \(q=2,n=3,4\), treated in §4. The maximal cliques are precisely the full coordinate fibers: two vertices in a clique share one coordinate, and a third adjacent to both either shares it or must have both of their distinct other-coordinate values. Each fiber has \((q-1)q^{n-2}\ge2\) vertices, since avoiding two distinct given points gives that many projective forms, and dually for a hyperplane fiber (the two hyperplanes to avoid are distinct because \(c\) has no invariant hyperplane). Thus no other singleton fibers need be considered.

The intersection graph of the recovered row fibers is the connected bipartite graph with edge \(u\)–\(b\) precisely if \(b\) avoids \(u,cu\). Every hyperplane fiber is nonisolated by the preceding count. We verify point-side connectivity as follows.

* For \(q\ge4\), any two points \(u,w\) admit a hyperplane avoiding \(u,cu,w,cw\): at most \(4A<\nu=qA+1\) hyperplanes are forbidden.
* For \(q=3\), at most three distinct forbidden points cannot exhaust the dual projective space, since \(3A<\nu\). If four distinct forbidden points exhaust it, the four dual hyperplanes must form a pencil. Indeed, there are \(3^{n-1}\) dual points outside the first hyperplane, and each other hyperplane has \(3^{n-2}\) points there. Covering forces these outside portions to be pairwise disjoint. Thus each intersection of two of the other hyperplanes, of vector dimension \(n-2\), equals their respective intersections with the first hyperplane, and all four share this codimension-two subspace. Dually the four original points lie on one projective line, making the span of \(u,w\) invariant under \(c\), impossible.
* For \(q=2,n\ge5\), a functional taking value 1 on each of \(u,cu,w,cw\) exists exactly when there is no odd linear relation among these four vectors. Since all are nonzero, the only possible obstruction is that one of the four triples sums to zero. For fixed \(u\), each such triple determines at most one \(w\): the relevant maps in \(w\) are \(I,c,I+c\), all invertible. Thus at most four \(w\)'s fail. With \(2^n-1>10\), any two point fibers can reach each other through a third point having a common hyperplane neighbor with each.
  
The column intersection graph is the same connected graph with types interchanged, via \((a,v)\mapsto(c^{-1}v,a)\). Hence on each side its two natural fiber types are intrinsic up to interchange.

## 3. Recovering the projective transformation

Link a row fiber to a column fiber when some pair of their elements is comparable in (1). For a point row fiber \(u\) and a hyperplane column fiber \(a\), this means exactly \(u\in a\). Necessity follows from (1). If \(u\in a\), choose any row hyperplane \(b\) avoiding \(u,cu\). Then \(b\ne a,ca\) and some point \(v\) in \(b\) is outside \(a\cup ca\): a vector space is not the union of two proper subspaces. This produces the link. Dually a row hyperplane \(b\) and column point \(v\) link exactly if \(v\in b\): take any column hyperplane \(a\) avoiding \(v,c^{-1}v\), then take \(u\) in \(a\) outside \(b\cup c^{-1}b\).

Point fibers \(u,v\) link exactly when \(v\notin\{u,cu\}\). If \(v\) is one of those two points, no valid row hyperplane contains it. Otherwise there is a hyperplane \(b\) through \(v\) avoiding \(u,cu\), and a hyperplane \(a\) through \(u\) avoiding \(v,c^{-1}v\), independently. To justify the choice even at \(q=2\), in the dual space of forms vanishing on the required center, each excluded point defines a proper subspace of forms vanishing there, and the union of two proper subspaces cannot fill it. Hyperplane fibers \(b,a\) link exactly when \(b\notin\{a,ca\}\): then independently choose \(u\) in \(a\) outside \(b,c^{-1}b\) and \(v\) in \(b\) outside \(a,ca\). The degrees \(A\) for the mixed types and \(\nu-2\) for the same types differ for \(n\ge3\). Thus an isomorphism either preserves both type assignments or swaps both at once.

We can normalize away a simultaneous swap. Indeed \((U,W)\mapsto(W^\circ,U^\circ)\), where the circle is annihilator in \(V^*\), is an order isomorphism to the interval for \(c^*\) on \(V^*\). The complement condition follows by applying \(c^*\) to the annihilator decomposition for \(cU\oplus W\), and this map swaps the types on each selected rank. A Singer multiplication map is conjugate to its dual by the nondegenerate field trace pairing \(\operatorname{Tr}_{\mathbf F_{q^n}/\mathbf F_q}(xy)\), so for a given Singer cycle we obtain a type-swapping automorphism after this identification.

For an isomorphism preserving types, write \(\phi,\eta\) for the induced permutations of row points and column points, respectively. Incidence of row points and column hyperplanes is recovered exactly, so \(\phi\) is induced by a projective semilinear map by the [fundamental theorem of projective geometry](https://www.math.uwaterloo.ca/~cgodsil/pdfs/bigGeom.pdf#page=187). Here point–hyperplane incidence suffices because every subspace, and hence every projective line, is an intersection of hyperplanes. The forbidden links between point fibers are intrinsically the union of the two matchings \(v=u\) and \(v=cu\). Together they form a single alternating cycle of length \(2\nu\), since \(c\) acts transitively on the projective points. An even cycle has exactly two perfect matchings. Consequently an isomorphism to the interval for \(c'\) either sends the identity matching to the identity matching, giving \(\eta=\phi,\ \eta c=c'\phi\), or sends it to the other matching, giving \(\eta=c'\phi,\ \eta c=\phi\). These identities are of projective transformations. They give \(\phi c\phi^{-1}=c'\) or \((c')^{-1}\), respectively.

Conversely, an invertible semilinear map transports the decompositions and the inclusion tests, and multiplying \(c\) by any nonzero base-field scalar does not change \(cU\). Inversion preserves interval isomorphism type by \((U,W)\mapsto(cU,W)\). Projective transformations induced by linear maps are equal exactly when those maps differ by a scalar, so both projective semilinear conjugacy types indeed give poset isomorphisms.

## 4. The exact count and the two small binary cases

Fix a primitive element \(\theta\) of \(\mathbf F_{q^n}\). Each Singer cycle is conjugate to \(x\mapsto\theta^e x\) for a unit exponent modulo \(q^n-1\). Modulo base-field scalars the exponent is a unit modulo \(\nu\), and every such unit occurs: reduction of units from \(q^n-1=(q-1)\nu\) onto \(\nu\) is surjective by lifting separately at each prime power. Two exponents yield projectively semilinearly conjugate maps, up to inversion, exactly when their residues differ by a multiplier \(\pm p^j\) modulo \(\nu\). To see necessity, strip off the base-field Frobenius of a semilinear conjugacy by a Frobenius on the full extension; linear similarity then equates the irreducible characteristic polynomials, whose roots are the \(n\) \(q\)-Frobenius conjugates. A scalar in \(\mathbf F_q^\times\) disappears modulo \(\nu\). Conversely full-field Frobenius and inversion supply these relations, together with scalar multiplication.

The order of \(p\) modulo \(\nu\) is \(nf\): it divides \(nf\), and every proper divisor is at most \(nf/2<(n-1)f\), too small for \(p^j-1\) to reach \(\nu>p^{(n-1)f}\). The only possible exponent for \(p^j=-1\) in this cyclic subgroup would be \(j=nf/2\) if integral; again \(p^j+1<\nu\) since \(n\ge3\). Thus the multiplier subgroup has order \(2nf\) and acts freely on \((\mathbb Z/\nu)^\times\). For \(q=2,n=3,4\), the cases not treated by the intrinsic coordinate reconstruction, \(\nu=7,15\) and \(\varphi(\nu)=2n\), so there is already one multiplier orbit. Semilinear transport and inversion give one isomorphism type in each, and the same classification and count follow. At \(q=3,n=3\) we get \(\varphi(13)/6=2\); at \(q=2,n=5\) we get \(\varphi(31)/10=3\).
