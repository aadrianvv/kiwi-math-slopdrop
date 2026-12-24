# Triangle-free graph covers do not give a universal Hutchcroft–Münch reduction

Research draft, 17 December 2026. A structural obstruction to graph covers in the local-isomorphism sense, independent of the positive Hall-balanced quotient criterion. The example below is itself a strip, so no new volume bound for it is asserted.

**Cover obstruction.** Let \(F\) be a finite connected simple graph of minimum degree at least two, with a vertex of degree at least three, and with no simple 4- or 5-cycle (triangles allowed). Let \(H\) be any connected locally finite simple graph. Let \(p:X\to H\square F\) be a connected triangle-free graph cover, i.e., every map between neighbor stars is bijective. Call an edge of \(X\) vertical or horizontal according to the product direction of its projection. There is no full-support nearest-neighbor kernel \(P\) on \(X\), holding allowed, with nonnegative Ollivier curvature for \(Q=(I+P)/2\), under either of the following hypotheses: the cover has finite degree, or \(\inf_{x\sim y}P(x,y)>0\). Neither reversibility, normalized degree weights, nor compatibility with a kernel on the base is required.

Fix a vertical edge \(u v\). On \(\{u,v\}\cup N_X(u)\cup N_X(v)\) set a potential \(g\) as follows:
\[
\begin{array}{c|ccc}
 &\text{other vertical neighbors}&\text{horizontal neighbors}&\text{center}\\\hline
u&-1&0&0\\
v&2&1&1
\end{array}
\]
The adjacent endpoint in each other's neighborhood already has its indicated center value. No third vertex belongs to both neighborhoods because \(X\) is triangle-free.

This is 1-Lipschitz for the full graph distance in \(X\). A point of value \(-1\) cannot be adjacent to \(v\) by triangle-freeness, nor to a horizontal neighbor of \(v\), since their projections differ in both product coordinates. The same argument excludes an adjacent \(0,2\) pair. Finally take \(w\) of value \(-1\) and \(z\) of value \(2\). They project to the same \(H\)-coordinate. Write \(u_F,v_F,w_F,z_F\) for their \(F\)-labels. If \(w_F=z_F\), \(w,z\) are distinct lifts of one base point, so their distance is at least three: no edge projects to a loop and a length-two path between them contradicts injectivity on its middle star. If \(w_F\ne z_F\), these four \(F\)-labels are distinct by the definition of other neighbors and bijection on each star. A length-one path would project to the fourth edge of a forbidden simple 4-cycle. A length-two path must be vertical throughout (a pair of horizontal steps would not change the \(F\)-label). Its intermediate \(F\)-label distinct from \(u_F,v_F\) would create a simple 5-cycle. If the intermediate label equals \(u_F\), uniqueness of path lifting puts the intermediate vertex at \(u\), and the last edge forms the actual triangle \(u,v,z\). If it equals \(v_F\), the actual triangle is \(u,v,w\). Both are forbidden. This checks every pair whose values differ by more than one. Extend globally by the McShane formula \(\widetilde g(x)=\min_{a\in\{u,v\}\cup N_X(u)\cup N_X(v)}(g(a)+d_X(a,x))\). The extension agrees on the entire support of both lazy laws.

Put \(s(x)=\sum_{y:\,xy\text{ vertical}}P(x,y)\), and use nonnegative curvature on \(u,v\) with \(\widetilde g(v)-\widetilde g(u)=1\). Writing \(L=P-I\), this gives \(L\widetilde g(v)\le L\widetilde g(u)\), i.e.
\[
 s(u)+s(v)\ \le\ 2(P(u,v)+P(v,u)). \tag{1}
\]
Indeed the horizontal increments are zero, the vertical increments at \(u\) are \(+1\) toward \(v\) and \(-1\) on the remaining vertical edges, and those at \(v\) are the opposite.

A vertical connected component \(Y\) projects onto a single copy of \(F\) and covers it with bijective vertical neighbor stars. Surjectivity follows by lifting vertical paths from any starting vertex in \(Y\). For a finite-sheet cover \(Y\) is finite because \(F\) is finite and every base vertex has at most the number of sheets as lifts. Sum (1) over all edges of \(Y\):
\[
 \sum_{x\in Y}(d_Y(x)-2)s(x)\le0.
\]
This is impossible: every summand is nonnegative, and a lift of the degree-three-or-more base vertex has strictly positive \(s(x)\).

For the uniformly elliptic version suppose \(Y\) is infinite and put \(\delta=\inf_{x\sim y}P(x,y)>0\). The full support of \(P\) is symmetric, hence weakly reversible in the sense of [Ding–Liu–Zhou, Theorem 2.1](https://arxiv.org/pdf/2612.15157), whose hypotheses permit holding and do not require detailed balance. That theorem gives a polynomial upper bound for ambient balls. Intrinsic vertical balls \(A_r=B_Y(o,r)\) lie in the corresponding ambient balls, hence also have a polynomial upper bound. Let \(L_0=\mathrm{diam}(F)\). There is a sequence \(r\to\infty\) with \(|A_{r+1}|/|A_{r-L_0}|\to1\); otherwise a fixed ratio greater than one along all sufficiently large step-\((L_0+1)\) radii gives exponential growth. Each vertex in \(A_{r-L_0}\) can reach by a lifted vertical path of length at most \(L_0\) some lift in \(A_r\) of a fixed degree-three-or-more vertex. Since the degree of \(Y\) is at most \(\Delta(F)\), the number of these occupied lifts is at least \(|A_{r-L_0}|/C_F\), for instance \(C_F=(\Delta(F)+1)^{L_0}\). Summing (1) over vertical edges internal to \(A_r\), the right side is at most \(2\sum_{x\in A_r}s(x)\). Using \(s(x)\le1\), this yields
\[
 \sum_{x\in A_r}(d_Y(x)-2)s(x)
 \ \le \ |\partial_E^Y A_r|
 \ \le \ \Delta(F)(|A_{r+1}|-|A_r|).
\]
The left side is at least \(\delta|A_{r-L_0}|/C_F\), while the right side is \(o(|A_{r-L_0}|)\) on the sequence. This is a contradiction. If \(Y\) is finite, use the preceding argument.

## Actual simple graph of nonnegative curvature

Let \(F_2\) be the friendship graph of two triangles sharing exactly their center and \(G=\mathbb Z\square F_2\). It is simple of maximum degree six. The standard half-lazy simple random walk has nonnegative curvature by these exact plans. Write \(a=6\) for the degree of a center, \(b=4\) for a tip, and \(n=2\) for the number of axial neighbors.

- Axial edge: translate the whole lazy law one unit in the axial direction, at cost one.
- Edge between the two tips in a triangle: at denominator \(2b\), cancel one at the shared center and one at each endpoint; send the remaining \(b-1\) held units to the other endpoint. Match the \(n\) axial copies at cost one each, giving total cost \(b-1+n=5\le2b\).
- Center \(u\) to tip \(v\): let \(w\) be the mate of \(v\) in its triangle and \(p,q\) the other two tips. At denominator \(2ab=48\), cancel \(a\) units at \(u\), \(b\) at \(v\), and \(b\) at \(w\). Send \(b\) units at each axial copy of \(u\) to the corresponding axial copy of \(v\) (cost one per unit). The residual 2 units at each axial \(v\) are sent from \(u\) (cost two). Send 2 units from \(p\) to the residual demand at \(w\), and the remaining \(2b-2\) units at \(p,q\) to \(v\) (all cost two). The remaining \(a(b-1)-2n=14\) units at \(u\) go to \(v\) at cost one, meeting exactly its residual demand there. Total cost \(nb+4n+4b+[a(b-1)-2n]=46\le48\).

The same computation applies to \(\mathbb Z^2\square F_2\) with \(n=4,\ a=n+4,\ b=n+2\); the central-edge cost is \(2ab-(4-n)\). Restriction to \(n=2,4\) is deliberate; no analogous simple-product assertion for higher \(n\) is made.

The cover obstruction is strictly stronger than failure of a distance-one auxiliary coupling: it rules out every local-star-bijective triangle-free covering representation, arbitrary sheet signs, and even arbitrary reweighting subject to the stated ellipticity condition if needed. It does **not** rule out the branch's closed-neighborhood double-copy construction with extra rung edges, because that need not be a cover of the original simple graph, and does not rule out quotients or more general coarse simulations. In fact \(G\to\mathbb Z\) is Hall-balanced with matching equal friendship labels in consecutive fibres, so the independent positive quotient theorem applies. No priority claim.