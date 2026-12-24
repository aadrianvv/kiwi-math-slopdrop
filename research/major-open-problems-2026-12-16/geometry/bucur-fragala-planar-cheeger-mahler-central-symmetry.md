# The planar Cheeger–Mahler inequality without reflection symmetry

**Research draft, 19 December 2026.** [Bucur–Fragalà (2018), *Reverse Faber–Krahn and Mahler inequalities for the Cheeger constant*](https://doi.org/10.1017/S0308210518000124), pp. 913–937, prove the Cheeger–polar product bound for planar **axisymmetric** bodies. In the [author's 2016 CIRM slides, pp. 21–22](https://www.cirm-math.fr/ProgWeebly/Renc1489/Fragala.pdf#page=21), the optimization is explicitly modulo transformations, and the proved case is the special \(Q_\pm\)-position for axisymmetric bodies. Their separate reverse Faber–Krahn inequality for the Cheeger constant already covers all centrally symmetric planar bodies; that is not the polar-product question addressed here. We extend the product theorem to every origin-symmetric planar convex body, with its usual John position as an explicit simultaneous normalization for the body and its polar. The proof uses Florian's prior area-sum theorem, not any new claim on the ordinary area product. Neither the Dirichlet-eigenvalue analogue nor the arbitrary nonsymmetric problem is asserted.

For a planar convex body \(L\) with interior, write \(h(L)\) for its Euclidean Cheeger constant, the infimum of perimeter divided by positive area over subsets of its interior, and \(L^\circ=\{y:x\cdot y\le1\ \forall x\in L\}\) when \(0\in\operatorname{int}L\). Set
\[
\mathscr C(K)=\inf_{T\in\mathrm{GL}_2(\mathbb R)}h(TK)\,h((TK)^\circ),
\qquad K=-K.
\]
**Theorem.** If the John ellipse of \(K\) is the Euclidean unit disk \(B\), then
\[
h(K)\,h(K^\circ)\le \frac{(2+\sqrt{\pi})^2}{\sqrt8},
\]
with equality precisely for the squares circumscribed about \(B\). Thus the supremum of \(\mathscr C\) over all origin-symmetric planar convex bodies is \((2+\sqrt{\pi})^2/\sqrt8\), and its maximizers are precisely the centered parallelograms. Among linear images of a centered parallelogram, the infimum is attained exactly at its square images.

## 1. Two elementary bounds in John position

Let \(a=|K|\) and \(b=|K^\circ|\). We have \(B\subset K\subset\sqrt2 B\) by the origin-symmetric John theorem, so \(a\ge\pi\), the inradius of \(K\) is one, and that of \(K^\circ\) is at least \(1/\sqrt2\). The area bound \(a\le4\) is the planar symmetric John volume-ratio bound (also immediate from the usual John contact criterion): take a finite symmetric set of unit John contact normals with its positive identity decomposition. The tangent polygon cut out by their support lines contains \(K\) and has the same John disk by that criterion. It therefore lies in \(\sqrt2 B\). The contacts have successive angular gaps \(\alpha_i<\pi\) (by symmetry and spanning), so the intersection vertex of successive tangent lines has radius \(\sec(\alpha_i/2)\); consequently \(\alpha_i\le\pi/2\). Its area is \(\sum_i\tan(\alpha_i/2)\le(2/\pi)\sum_i\alpha_i=4\), by convexity of tangent on \([0,\pi/4]\). Also \(K^\circ\subset B\). [Florian's area-sum theorem (1995 polygon case; 1996 full convex-set statement, pp. 171–172)](https://mathematica-pannonica.ttk.pte.hu/articles/mp07-2/mp07-2-171-176.pdf#page=1) applied to \(K^\circ\), whose polar is \(K\), gives
\[
b\ge 6-a.
\]

For any planar convex \(L\) of area \(A\) and inradius \(r\), put \(L_t=\{x:x+tB\subset L\}\). The [Kawohl–Lachand-Robert inner Cheeger formula, Theorem 1](https://www.mi.uni-koeln.de/mi/Forschung/Kawohl/kawohl/CheegerConvexR-2.pdf#page=2) says \(h(L)=1/t_*\), where \(|L_{t_*}|=\pi t_*^2\). Translating an inball center to zero gives \((1-t/r)L+tB\subset L\) for \(0\le t\le r\), by convexity and \(rB\subset L\). Hence \(|L_t|\ge (1-t/r)^2 A\). Evaluating at \(t_*\), or comparing the unique crossing, yields
\[
 h(L)\le r^{-1}+\sqrt{\pi/A}.
\tag{1}
\]
Apply (1) on both sides of polarity using the listed inradii and \(b\ge6-a\). With \(s=\sqrt\pi\) this gives
\[
 h(K)h(K^\circ)\le F(a):=(1+s/\sqrt a)(\sqrt2+s/\sqrt{6-a}),\qquad a\in[\pi,4].
\tag{2}
\]
The two factors, and hence their product, are log-convex on \([3,4]\): \(x\mapsto x^{-1/2}\) is log-convex on \(x>0\), sums of positive log-convex functions are log-convex, and the affine change \(x=6-a\) preserves the property. At the endpoints,
\[
 F(3)=\sqrt2+\frac{1+\sqrt2}{\sqrt3}s+\frac{s^2}{3}
 <\sqrt2+\sqrt2\,s+\frac{s^2}{2\sqrt2}=F(4),
\]
since \(3+2\sqrt2<6\) and \(2\sqrt2<3\). Thus (2) is strictly below \(F(4)=(2+s)^2/\sqrt8\) for \(a<4\). Equality at \(a=4\) requires \(b=2\), because the second factor in (1) is strictly decreasing in \(b\). Florian's equality case then makes \(K^\circ\) an inscribed square and \(K\) its circumscribed dual square. For either square the erosion inclusion in (1) is equality, proving sharpness in John position. The scalar argument additionally bounds the gap in (2) below by \((4-a)[F(4)-F(3)]\) from ordinary convexity of \(F\).

## 2. Attainment in the affine orbit

Any centered convex \(K\) as in the theorem has a linear image in John position, so any nonparallelogram has \(\mathscr C(K)<F(4)\). To check the opposite bound for a centered parallelogram, let \(L\) be any of its linear images; let \(A=|L|\), \(p,q\) be its half-widths measured perpendicular to its two pairs of sides, and \(\theta\) the angle between the two unit side normals. For \(0\le t\le\min(p,q)\), parallel inward shifts give
\[
|L_t|=A(1-t/p)(1-t/q)\le A(1-t/\sqrt{pq})^2\le A(1-2t/\sqrt A)^2.
\]
Here \(A=4pq/|\sin\theta|\ge4pq\); both parenthesized square roots are nonnegative on this range. The first inequality is arithmetic–geometric mean on \(1/p,1/q\). At the Cheeger crossing this gives \(h(L)\sqrt A\ge 2+s\), and equality requires \(p=q\) and \(|\sin\theta|=1\), exactly the square. The same applies to the parallelogram \(L^\circ\). Their area product is \(8\), either by linear invariance or direct computation on the square and its diamond polar. Consequently \(h(L)h(L^\circ)\ge(2+s)^2/\sqrt8\), with simultaneous equality on the square. This proves the claimed affine-orbit supremum and both equality statements.