# Mixed heavy stars force superlinear odd-detector support in dimension three

**Theorem.** Fix \(c\ge15/4\). With high probability in \(Y_3(n,c/n)\), simultaneously for all odd primes, a 2-cocycle evaluating nontrivially on integral torsion has support size
\[
                        \Omega_c\!\big(n^{6/5}(\log n)^{-1/5}\big).
\]
More precisely its support edges of codegree \(>n/200\) have more than \(\kappa_c(n/\log n)^{1/5}\) distinct endpoints (up to integer rounding), for some \(\kappa_c>0\). Unlike the anchor-only result, this allows arbitrary mixtures of triangles with zero, one, two, or three anchor vertices. It covers the whole supercritical range \(c>c_3\) but is not odd-torsion vanishing at those densities. The proof uses the intrinsic three-dimensional block obstruction and the weighted sparse-support theorem already frozen; no finite-field rank limit is assumed.

## 1. Sparse theorem with one deleted face; light-component counts

The sparse-support theorem remains true for a relative private-row detector on \(Y\) with **at most one sampled tetrahedron deleted**, uniformly in the deletion and in the nominated low-codegree rows. Here a relative detector is a map on the restricted boundary cokernel detecting some of its integral torsion. To check this extension in [the sparse-support companion](linial-meshulam-sparse-support-barrier.md), minimize support within the nominated rows, preserving nonzero evaluation on fixed relative torsion. The row rank on that support is full rationally by subtracting an integral primitive left-null vector otherwise; a connected component suffices by splitting. All witness and marked basis faces are sampled and distinct and the same four-mark excess holds. If \(B\) tetrahedra have exactly one support facet, at most one can now be sampled. The factor \((1-p)^B\) in the certificate count is replaced by \((1-p)^B(1+Bp/(1-p))\), with \(p=c/n\). Since \(B\le ns\), this adds only \(1+O_c(s)\) to the previous \(n^{-1}\sum_s\operatorname{poly}(s)e^{-.07s}\) upper bound. No union over the deleted index is necessary. For the relative version the four-mark certificate uses only the cokernel on its rows, exactly as in the original proof. In particular any nominated private rows of max support edge-codegree at most \(n/100\) have no odd torsion in that restricted cokernel after the deletion.

Let \(a=|A|\) and consider an anchor set \(A\). Let \(Y_{\le1A}\) consist of all present top faces containing at most one anchor, together with the whole skeleton. A **light support** is a family of triangles with at most one anchor and edge-codegree \(\le n/200\) supporting an actual cocycle on \(Y_{\le1A}\). It need not be a detector. Join its triangles when they lie together in a present face of \(Y_{\le1A}\). A light component means a component of this graph. All selected components below belong to a common light support (possibly different when a new event is tested); their support sets are disjoint, and the union of any selection is still cocyclic on \(Y_{\le1A}\). An **interface** of a light component is a sampled tetrahedron with exactly two anchors touching that component. A simplex of this kind has two light faces and can meet at most two light components.

We will use the following uniform bounds for all \(A\) of a fixed size \(a\le C_c (n/\log n)^{1/5}\), with the implicit upper bound here any fixed constant, not yet the final small one. For any light support, with high probability:
\[
\begin{array}{ll}
 \text{every light component has at most } K=C_c(a+1)\log n \text{ triangles}; &(i)\\
 \text{each has at most } D=C_c(a+1) \text{ interfaces}; &(ii)\\
 \text{at most } R=C_c(a^3+(a+1)\log n) \text{ have at least two interfaces}. &(iii)
\end{array}                                                     \tag{1}
\]
As usual constants can increase between statements.

Here and in §2 we use the weighted alternating tree series \(F=F_c\) of the sparse-support proof:
\[
       F(z)=z\exp\{c((1+F(z))^3-1)\},\qquad
       [z^s]F\le y\big(y e^{-c((1+y)^3-1)}\big)^{-s}.
\]
A witness tree starts from a specified support triangle, with unordered distinct top children at each support node and one to three chosen new support children at each top node. Assigning labels and presence weights gives this series, since each top child has at most \(n\) fourth-vertex choices multiplied by \(c/n\), and permutations of top children at the same support node give the exact factorial division. For a union of selected components of total size \(s\), the single-touch forbidden set in \(Y_{\le1A}\) has size at least \(ns(1-3/n-3/200-a/n)\): use the sparse singleton estimate and discard at most \(a\) choices per support triangle. Thus the useful tree coefficients are \(\rho_s=[z^s]F\,x^s\) with
\[
 x=e^{-c(1-3/n-3/200-a/n)}.
\]
We can take \(y=3/50\); indeed \((1+y)^3-1=.191016\) and \(\log(1/y)<2.814\), giving
\[
 F(x')\le .06,\quad \rho_s\le .06e^{-.1s},\qquad
 x'=x\exp\{p a/(1-p)\},\quad p=c/n,                             \tag{2}
\]
for large \(n\), since \(a/n=o(1)\), \(c\ge15/4\), and the ratio of \(x'\) to the evaluation radius has logarithm less than \(-.1\). These bounds apply simultaneously to a forest of selected light components: count their rooted trees by the product of shape weights, require that all support sets and all witness top faces are disjoint (true for actual different components), and use the singleton-absence factor on their union. It factors as \(x^{\sum s_i}\). Ignoring incompatible codes for the combinatorial upper bound does not require independence of their singleton-absence events; presence and the union's absence set are independent because they use distinct tetrahedra. No assignments of cochain values are counted.

For (i) choose any root in at most \(n^3\) ways and sum the exponentially decaying tail in (2), then union bound over the at most \(n^a\) anchor sets. For (ii) in addition to the first certificate require \(D\) distinct interface faces among at most \(aK\) candidates: an eligible light triangle has one anchor and can acquire one more by adjoining at most \(a\) vertices. The extra cost is at most \((caK/n)^D\le n^{-D/2}\) eventually. Take \(D\ge10(a+1)\), using (i) for sizes. For (iii), select two distinct interfaces of each multi-interface component. Sharing a selected interface gives a conflict graph of maximum degree two, hence at least a third can be selected with disjoint chosen pairs. To count \(r\) components with disjoint pairs, choose a first interface (at most \(a^2n^2\) tetrahedra with exactly two anchors), one of its two light facets as root, its witness tree, and a second interface among at most \(a s\) choices. The two interface presence factors multiply to \(p^2\). The weighted count per component is at most \(C_c a^3\sum_s s\rho_s\le C'_c a^3\). All witness and interface faces required present are disjoint across these selected components; for the former this follows because they are true components. Use the forest absence bound above. Counting unordered choices divides by \(r!\), since distinct labeled support components and marked faces give all orders, so the probability is at most \((C'_c a^3)^r/r!\). Choose \(r\ge e^2 C'_c a^3+4(a+1)\log n\) and union over \(A\). This proves all of (1). Bounds (i)–(iii) are existence counts for arbitrary cochains and all fields, not independent samples of possible components.

## 2. Uniform clean-link geometry despite adaptively contaminated edges

For \(e=\{a_1,a_2\}\subseteq A\) let \(L_e\) be the link graph on the \(N=n-a\) outside vertices. With respect to a putative light support, call an edge \(uv\) of \(L_e\) touched if at least one of the light faces \(\{a_1,u,v\},\{a_2,u,v\}\) is in that support. Consider **any** graph on these vertices contained in \(L_e\) that retains every untouched link edge. We prove uniformly over \(A,e\), all light supports, and all such graphs that there is a component of size \(>N/2\) and all other components have size at most \(K'=C_c(a+1)\log n\).

For a fixed cut \(W,V\setminus W\) with \(Q=|W|(N-|W|)\) possible crossing edges, the event of no crossing in one such graph requires every sampled crossing face to be touched. For an actual realization, assign each sampled crossing face to one of the light components containing one of its two light support faces. Make exactly one assignment per crossing face. In each used component choose one of its assigned crossing faces as primary and its incident light face as root. The primary crossing faces are distinct. Each of its remaining assigned crossing faces is among at most \(a s\) positions for that component of size \(s\). Sum over the sets of primary crossing faces, over root choices and witness trees of the selected components, and over the extra assigned faces. This covers all realizations; we only use certificates with disjoint support sets, witness faces, and distinct assigned crossing faces.

For \(r\) primary and \(j\) extra assigned faces, the **exact** crossing event (these present, all other crossing absent) has probability \((1-p)^Q(p/(1-p))^{r+j}\). It is independent of the witness and forbidden events in \(Y_{\le1A}\). The extra choices for a component of size \(s\) cost at most \((1+p/(1-p))^{a s}\le\exp(pa s/(1-p))\), absorbed into \(x'\) of (2). There are at most two root choices per primary. The forest series for each primary root is now at most \(F(x')\). Therefore the cut probability, allowing the unspecified light support, is bounded by
\[
 (1-p)^Q\sum_{r=0}^{Q}\binom Qr
       \left(2F(x')\frac p{1-p}\right)^r
 \ \le\ (1-.88p)^Q\ \le e^{-.88p Q}.                           \tag{3}
\]
Crucially we did not assume the light support or its touched edges independent of the link. Further, any specified interior spanning tree in \(W\) has all its presence faces disjoint from the crossing faces and from the reduced \(Y_{\le1A}\) witnesses. Requiring it multiplies the same bound by \(p^{|W|-1}\). Optional extra-face counting always ranges over actual crossing faces for the indicator product; the overcount by all \(a s\) possibilities is applied only to counts after the probabilities are factored.

For \(K'\le w=|W|\le N/4\), use an interior spanning tree (at most \(w^{w-2}\) choices) if \(W\) is a component. The bound summed over \(W\) of that size is at most
\[
          C_c n (ec)^w
              \exp[-.88 c w(N-w)/n]\le C_c n e^{-.10w}
\]
eventually: \(N/n=1-o(1)\), and \(1+\log c-.66c<-.15\) at \(c=15/4\) and decreases thereafter. For \(N/4\le w\le N/2\) use (3) without the spanning tree. With \(u=w/N\), \(\lambda=.88 cN/n\ge3.28\) eventually, the entropy bound is \(\exp[N(H(u)-\lambda u(1-u))]\). On \(u\in[1/4,1/2]\),
\[
  H(u)/u\le -\log u+1-u/2,\qquad
  \lambda(1-u)+\log u-1+u/2>.19 .
\]
The first follows by expanding \(-(1-u)\log(1-u)/u\); the second is concave in \(u\) and checked at endpoints at \(\lambda=3.28\). Hence such a cut is exponentially unlikely. Sum over sizes and the at most \(n^{a+2}\) choices of \(A,e\), taking \(K'\) large as stated. If every component had size \(<K'\), union components until the size is between \(N/4\) and \(N/2\), contradicting the absence of that cut. Thus there is a component \(>N/2\), and all others have size \(<K'\). Every bound is for actual putative supports via their certificates, so no additional union over supports or fields is made.

## 3. Routing across once-attached light components

Suppose \(q\) is an odd detector and all endpoints of its support edges of codegree \(>n/200\) are in \(A\). Write \(q_L\) for its restriction to triangles with at most one anchor. This is a light support cocycle on \(Y_{\le1A}\): the other faces cannot occur in that subcomplex, and any edge of a light triangle is not an edge wholly in \(A\), hence its codegree was at most \(n/200\). The controls §1–2 hold for \(q_L\). For each pair \(e=[a_1,a_2]\) put \(q_e(v)=q([a_1,a_2,v])\) on the outside link vertices. The equation for \([a_1,a_2,u,v]\) says that the difference of these two \(q_e\)-values is minus the light flux (the sum of the oriented light contributions) at this tetrahedron.

Call a light component multi if it has at least two interfaces, and once if it has exactly one. For each \(e\) define the following effective clean graph on its link:
* Omit any edge whose type-two-anchor tetrahedron touches a multi component, and mark both its endpoints.
* For every remaining edge, omit it if a once component has nonzero mod-\(p\) flux on its tetrahedron. Retain it otherwise.

An untouched link edge is retained. On all retained edges the light flux vanishes, so \(q_e\) is constant on effective clean components. The distinction between nonzero **component flux** and a nonzero light face is important: a once component's two light contributions might cancel. We retain edges with no individually adjustable flux, avoiding routing across such a cancellation. Mark also the outside vertex of any exactly-three-anchor tetrahedron on each of its three anchor pairs. By §2 the largest effective clean component has size \(>N/2\), all others have size at most \(K'\). Subtract integral edge coboundaries (as in the anchor-only proof) to normalize \(q_e=0\) on each largest component. This does not change \(q_L\) or any graph or mark.

For a once component \(C\), its restricted top boundary cokernel in \(Y_{\le1A}\) has no odd \(p\)-torsion. Indeed this matrix on rows \(S_C\) agrees, up to zero columns, with the matrix in the full \(Y\) after deleting its sole interface tetrahedron; no face with at least three anchors touches these rows. Apply the one-deleted-face sparse consequence of §1. Thus the mod-\(p\) cocycle \(q_L|_{S_C}\), a homomorphism of its restricted cokernel to \(\mathbb F_p\), has an **integral** lift on these same rows (lift on the free summand; the finite summand maps to zero). The lift has integer flux on the sole interface, nonzero modulo \(p\) whenever the mod-\(p\) flux is nonzero. We may scale this integral lift by any fraction with denominator prime to \(p\) to supply any prescribed value in \(\mathbb Z_{(p)}\) at that interface if needed.

We construct one \(\mathbb Z_{(p)}\) cocycle to subtract modulo \(p\). On a triangle with exactly two anchors \(e\), use the same integer representative of \(q_e\) throughout each **unmarked non-largest** clean component and value zero on marked components and the largest. It is zero on core triangles. Its gradient along a retained link edge is zero. On an omitted edge touching a multi component both endpoints were marked, so gradient zero there as well. On each other omitted edge choose a once component giving nonzero flux there; add its supported integral lift scaled in \(\mathbb Z_{(p)}\) to cancel the prescribed gradient. A once component is chosen at most once, because it has just this one interface. All additions use only original light support positions. The resulting cochain is closed on \(Y_{\le1A}\), on every two-anchor top face by construction, on every three-anchor top face (all outside contributions marked zero, core contribution zero), and on all-anchor tetrahedra trivially. A \(\mathbb Z_{(p)}\) cocycle kills integral torsion since \(\mathbb Z_{(p)}\) is torsion-free; its reduction modulo \(p\) has zero evaluation there as well. Therefore this subtraction preserves the detected value and may only shrink, not enlarge, the light support.

After subtraction, outside triangles with exactly two anchors are supported only in marked non-largest components. The number of exactly-three-anchor tetrahedra is \(O_c(a^3+(a+1)\log n)\) uniformly over \(A\), by the binomial exponential bound in the anchor-only proof. The number of interfaces touching multi components is at most \(RD\), from (1). Thus all marks (counting separately for each pair) are at most \(O_c(a^3+(a+1)\log n+RD)\). They yield at most
\[
                 O_c\big((a+1)^2(a^3+(a+1)\log n)\log n\big)   \tag{4}
\]
remaining nonzero triangles with exactly two anchors, since each marked non-largest component has size at most \(K'\). For \(a=\lfloor\kappa_c(n/\log n)^{1/5}\rfloor\) and \(\kappa_c>0\) sufficiently small this is at most \(n/200\) eventually: the leading bound is \(O_c(\kappa_c^5 n)\), and the terms involving lower powers of \(a\) are \(o(n)\).

An edge inside \(A\) now has support codegree at most \(a+n/200\); an edge with exactly one anchor has at most \(n/200+a\) (old light bound plus possible anchored third vertices); one entirely outside has at most \(n/200\), since no triangle with two anchors can contain it. These are all below \(n/100\). The sparse-support theorem contradicts nonzero odd evaluation. We had proved all estimates uniformly at this chosen \(a\), so any smaller set of heavy endpoints can be enlarged to it without losing the hypothesis on the light part. Finally \(\sum_e\deg_{\operatorname{supp}q}(e)=3|\operatorname{supp}q|\), so there are at most \(1200|\operatorname{supp}q|/n\) heavy-edge endpoints. This proves the claimed support lower bound.

**Boundary.** The proof does not eliminate cocycles with many heavy-edge endpoints or substantial dense supports. The high-density all-odd vanishing already covers \(c\ge200\); (4) is new control in the whole supercritical fixed-density range and identifies a remaining quantitative/global regime. No claim about the full homology law or the transition window follows.
