# An explicit contraction-or-segment certificate for Grünbaum’s incenter iteration

Branko Grünbaum, [*On quadrangles derived from quadrangles*](https://faculty.washington.edu/moishe/branko/BG214.Quads%20from%20quads%201.pdf#page=4), *Geombinatorics* 7 (1997), 5–8 ([journal contents](https://geombina.uccs.edu/past-issues/volume-vii)), asks which quadrangles under his incenter iteration converge to a point, and how to determine the length in the nonrectangular segment cases. He proves the limit of an \(a\)-by-\(b\) rectangle is a segment of length \(|a-b|\), in particular a point for a square. His subsequent [Part 2](https://faculty.washington.edu/moishe/branko/BG215.Quads%20from%20quads%202.pdf) and [Part 3](https://faculty.washington.edu/moishe/branko/BG216.Quads%20from%20quads%203.pdf) concern orthocenters and circumcenters, respectively, and do not give the incenter result below.

**Results.** For every quadrangle, including nonconvex or self-intersecting, there is an explicit uniform geometric error bound for the limit set. A finite strict four-point inequality certifies every positive-length limit, with quadratic improvement thereafter; if no iterate ever meets that inequality, the limit is a point. This determines the length and the limit set with a certified error from finitely many arithmetic steps, but is not a noniterative geometric description of the point locus. For **all parallelograms** we do have a noniterative criterion: the limit is a point exactly for rhombi. In all other parallelograms we give a positive convergent product and strict comparison with the rectangular formula. Targeted searches for the exact Grünbaum incenter construction and subsequent work did not locate either result. No novelty is claimed for ordinary nested convergence, the rectangle or square case, or the classical Japanese theorem that the four incenters of a convex cyclic quadrilateral form a rectangle.

## 1. The contraction-or-trap dichotomy

Write \(P\) for the labeled four-point list and \(\mathcal K(P)\) for its convex hull. One step replaces each point by the incenter of the triple formed by it and its two cyclic neighbors, so the unordered output is the set of four incenters obtained by omitting one point each. Thus the unordered iteration does not depend on the input cyclic order. We extend continuously to degenerate triples: for any \(u,v,z\) the incenter is the weighted mean with weights the lengths of its opposite sides. If the denominator is zero all three points coincide and we use that point. On collinear triples the resulting point is the median. All new points lie in the old hull.

Call \(P\) a *two-pair configuration* if it can be partitioned into two pairs with maximum pair diameter \(d\) and midpoint separation \(L>16d\). Put \(D=\operatorname{diam}\mathcal K(P)\). For the explicit constants
\[
\delta=10^{-4},\qquad \varepsilon=\delta^2/4,\qquad q=1-\varepsilon,
\]
if \(P\) is not a two-pair configuration, its next hull has diameter at most \(qD\).

To prove this, assume \(D>0\) and choose a unit direction from one new diameter endpoint to the other, when the new diameter is greater than \(qD\). Shift the old projections to occupy \([0,W]\). Then \(W>qD\), and the attaining new endpoint at each end is within \(\varepsilon D\) in projection of that end. There must be at least two old points within \(\delta D\) in projection of the lower end. Otherwise an output with projection within \(\varepsilon D\) must use the unique such old point \(u\) in its triple, and \(u\) itself has projection at most \(\varepsilon D<\delta D/2\). Each of the other points has projection at least \(\delta D\), and each has opposite-side weight at least \((\delta D/2)/(3D)=\delta/6\). The output projection is at least \(\delta^2 D/3>\varepsilon D\), a contradiction. Reflect the argument for the upper end. The two bands are disjoint, hence partition the four labels into two pairs.

The midpoint separation of these pairs is at least \(W-2\delta D\ge(1-\varepsilon-2\delta)D\). Any low-band point is separated in projection from any high-band point by at least this last quantity, and their full distance is at most \(D\). Comparing the two points in each band to one fixed point in the opposite band bounds their perpendicular displacement difference by \(2D\sqrt{1-(1-\varepsilon-2\delta)^2}\). The diameter within either band is at most
\[
 D\sqrt{\delta^2+4[1-(1-\varepsilon-2\delta)^2]}
 \le D\sqrt{\delta^2+8\varepsilon+16\delta}<D/20.
\]
For these constants \(16/20<1-\varepsilon-2\delta\); the strict two-pair inequality follows.

## 2. Once trapped, the midpoint segment has only a controlled remaining motion

Fix a pair \(u,v\) of diameter \(h=|u-v|\), midpoint \(a\), and a third point \(z\). Write \(A=|z-u|,\ B=|z-v|\). The incenter \(J(z)\) satisfies
\[
 J(z)-a=\frac{(B-A)(u-v)/2+h(z-a)}{A+B+h},\qquad
 |J(z)-a|\le h/2.                                                 \tag{1}
\]
The bound uses \(|B-A|\le h\) and \(A+B\ge2|z-a|\). It is valid also when the triple degenerates, by continuity.

If \(z,z'\) are the two members of the other pair, its midpoint is distance \(L\) from \(a\) and \(|z-a|,|z'-a|\ge L-d/2\). In (1), the numerator is \(2h\)-Lipschitz in \(z\), the denominator is \(2\)-Lipschitz, and the quotient has norm at most \(h/2\). Subtracting the quotients with one common denominator \(A+B+h\ge L\) gives
\[
 |J(z)-J(z')|\le 3h |z-z'|/L .
\]
The two triples having \(u,v\) as their majority pair form the new pair near \(a\); analogously for the other pair. Their new midpoint separation and maximum diameter satisfy
\[
 L'\ge L-d,\qquad d'\le3d^2/L\le(3/16)d,\qquad d'/L'\le(d/L)/5 .
\]
Thus the condition persists, and each sequence of pair midpoints (tracked by majority membership, independent of vertex labels) moves by at most \(d/2\) at each step. Starting from a trapped stage with parameters \(L,d\), each limiting midpoint lies within \(8d/13\) of its current midpoint; the limiting separation is at least \(L-16d/13>0\). Its endpoint segment is exactly the limiting hull.

Let \(\mathcal K_j=\mathcal K(I^jP)\). These are nested nonempty compact sets, and write \(\mathcal K_\infty\) for their intersection. Before the first trapped stage the diameter is at most \(q^jD\) by §1. If there is no such stage, the intersection is a point. If there is one, with index \(s\le j\), then \(d_j\le (3/16)^{j-s}d_s\le q^jD\); from (1) the hull at \(j\) is within \(d_j/2\) of its pair-midpoint segment, which is within \(8d_j/13\) of the terminal segment. Consequently for every input and every \(j\),
\[
 d_{\mathrm H}(\mathcal K_j,\mathcal K_\infty)\le 2q^jD .
\]
In particular \(\operatorname{diam}\mathcal K_j\) estimates the requested length with error at most \(4q^jD\), and the hull itself estimates both location and size. This gives a uniform logarithmic iteration budget in the desired absolute accuracy at fixed initial diameter. The strict two-pair test at some finite iterate is necessary and sufficient for a nonzero segment. The segment basin is open and the point locus closed, since each step is continuous. All statements extend to repeated labels and collinear intermediate stages in the convention stated above.

## 3. Exact classification and a scalar length formula for every parallelogram

After translating the center to the origin and relabeling, write the vertices as \(a+b,-a+b,-a-b,a-b\) with independent half-edges \(a,b\), lengths \(A=|a|\ge B=|b|>0\), and \(r=(a\cdot b)/(AB)\). Reflecting/reorienting the half-edges if needed, take \(r\ge0\). Set
\[
 \xi=\tfrac12(|a+b|+|a-b|),\quad
 \eta=\tfrac12(|a+b|-|a-b|),\quad
 S=A+B+\xi,\quad D_0=(A+\xi)(B+\xi).
\]
Here \(A\le\xi\), \(0\le\eta<B\), \(\xi^2+\eta^2=A^2+B^2,\ \xi\eta=ABr\). Central symmetry persists. The incenter barycentric formula, applied to the two consecutive corners \(a+b,-a+b\) and then taking their half-sum and half-difference, gives
\[
 a'=(1-Bp)a-Aq_0 b,\quad b'=(1-Ap)b-Bq_0a,\qquad
 p=S/D_0,\ q_0=\eta/D_0.                                        \tag{2}
\]
Equivalently \(p=1/(S-\eta)+1/(S+\eta)\), \(q_0=1/(S-\eta)-1/(S+\eta)\), since \(S^2-\eta^2=2D_0\). Both diagonal coefficients in (2) strictly exceed respectively \(Bq_0,Aq_0\): \(S-\eta=A+B+|a-b|>2A\ge2B\). Thus the output half-edges remain independent.

Let \(X=A^2-\eta^2=\xi^2-B^2\), \(Y=B^2-\eta^2=\xi^2-A^2\), \(U=X(A+\xi)/D_0\), \(V=Y(B+\xi)/D_0\), and \(M=\eta\sqrt{XY}/D_0\). The old-axis projections of \(a'\) and \(b'\) along their respective half-edges have positive lengths \(U,V\), and the two transverse components have equal absolute magnitude \(M\), by (2) and \(A^2B^2-\xi^2\eta^2=XY\). Set
\[
 A'=\sqrt{U^2+M^2},\qquad B'=\sqrt{V^2+M^2}.
\]
Moreover \(U-V=(A-B)[(A+\xi)(A+B)+(B^2-\eta^2)]/D_0\), by factoring \(U-V=[(A^2-\eta^2)(A+\xi)-(B^2-\eta^2)(B+\xi)]/D_0\). Hence order is preserved and
\[
 A'-B'=(A-B)\frac{U+V}{A'+B'}.
\]
Because \(\sqrt{z^2+M^2}\le z+M^2/(2z)\), 
\[
 1\le\frac{A'+B'}{U+V}
 \le 1+\frac{M^2}{2UV}
 = 1+\frac{\eta^2}{2(A+\xi)(B+\xi)}\le1+r^2/8,                 \tag{3}
\]
with a strict lower inequality if the input is nonrectangular. The last bound uses \(\eta=ABr/\xi\), \(\xi\ge A,B\), and \((A+\xi)(B+\xi)\ge4AB\).

A direct expansion of (2) gives
\[
 a'\cdot b'=\frac{\eta S XY}{D_0^2},\qquad
 A'^2=\frac{X A(A+\xi)[A(A+\xi)-2\eta^2]}{D_0^2},
\]
and the interchanged formula for \(B'^2\). For the first identity one may factor the coefficient after removing \(\eta/D_0^2\) as \((\xi^2-A^2)(\xi^2-B^2)(A+B+\xi)\). Since \(A(A+\xi)-2\eta^2\ge2X\) and \(B(B+\xi)-2\eta^2\ge2Y\), for the new cosine \(r'\) these formulas imply
\[
 0\le r'\le r\frac{S\sqrt{AB}}{2\xi\sqrt{(A+\xi)(B+\xi)}}\le \frac34r .
\]
For the last inequality, set \(u=A/\xi\le1,\ v=B/\xi\le1\); the ratio is \((1+u+v)\sqrt{u/(1+u)}\sqrt{v/(1+v)}/2\). If \(r=0\) the dot formula gives \(r'=0\). Finally the triangle inequality in (2) gives
\[
 B'\le B(1-Ap+Aq_0)= B(1-2A/(S+\eta))\le B^2/(A+B)\le B/2.
\]
The middle inequality uses \(S+\eta=A+B+|a+b|\le2(A+B)\).

Write \(D_{\mathrm{len}}\) for the limiting segment length, zero for a point. For a rhombus symmetry preserves \(A=B\) and both lengths go to zero. Otherwise \(B\downarrow0\) while (3) and \(\sum_j r_j^2\le16r_0^2/7\) give the exact positive limit
\[
 D_{\mathrm{len}}=2(A_0-B_0)\prod_{j\ge0}\frac{U_j+V_j}{A_{j+1}+B_{j+1}},
 \qquad
 2(A_0-B_0)e^{-2r_0^2/7}\le D_{\mathrm{len}}\le2(A_0-B_0).
\]
The scalar recursion above determines every product factor. The relative logarithmic error on truncating just before factor \(j\) is at most \(2r_0^2(9/16)^j/7\), and the upper bound is strict when \(r_0\ne0\) by (3). The center of the limit is the original parallelogram center. For \(r_0=0\) the product is one, recovering Grünbaum’s rectangle formula.
