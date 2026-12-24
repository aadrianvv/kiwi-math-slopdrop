# Continuous symmetric nests stay nested after recentering

Research draft, not externally refereed.

**Theorem.** Let \((A_t)_{0\le t\le1}\) be a family of nonempty compact sets in \(\mathbb R^d\), each centrally symmetric about \(c_t\), with \(A_s\subset\operatorname{int}A_t\) for \(s<t\). Suppose \(t\mapsto c_t\) is continuous. Then
\[
 A_s-c_s\subset\operatorname{int}(A_t-c_t)\qquad(s<t).
\]
Starting from non-strict nesting one obtains non-strict recentered nesting. No convexity or boundary regularity is required. More generally the symmetries can be any fixed compact orthogonal group acting about the respective centers, with no common fixed vector.

This answers [Dawson, *Open Problem Session*, Banach Center Publ. 84 (2009), no. 2, p. 217](https://www.impan.pl/shop/media/volume_intro/bc84-0-003.pdf#page=1). In the companion paper [Dawson, Lemma 2.1, Observation 2.2 and Remark 2.4, p. 92](https://www.impan.pl/shop/en/publication/transaction/download/product/86578#page=4), recentering a single pair is shown when the outer set is convex, and a nonconvex two-body counterexample is given; the continuous strongly nested case is explicitly left open. The continuous-nest hypotheses in the 2009 question imply continuous centers: each coordinate of \(c_t\) is half the sum of the minimum and maximum of that coordinate on \(A_t\). The maxima and minima are continuous from below by \(A_t=\overline{\bigcup_{p<t}A_p}\), and from above by \(A_t=\bigcap_{q>t}A_q\) and compactness, taking subsequential limits of extremizers in \(A_1\). This gives continuity also at the corresponding endpoints. We do not assert a Čebyšev property for the translational closure in a nonconvex hyperspace.

## 1. A finite rounding lemma

For vectors \(v_i\in\mathbb R^d\), suppose \(w=\sum_i f_i v_i\) with \(f_i\in[-1,1]\). Then some signs \(\epsilon_i\in\{-1,1\}\) satisfy
\[
 \Big\|w-\sum_i\epsilon_i v_i\Big\|\le d\max_i\|v_i\|.
 \tag{1}
\]
Indeed, take an extreme point of the nonempty compact polytope \(\{x\in[-1,1]^m:\sum_i x_i v_i=w\}\). At most \(d\) coordinates can be strictly between \(-1\) and \(1\), since a nonzero kernel variation on more than \(d\) such coordinates would disprove extremality. Round those coordinates to the nearer signs, moving each by at most one.

## 2. Recentering, including the strict interior margin

Write \(B_p=A_p-c_p=-B_p\). For any two indices \(p<q\), nesting and symmetry give both inclusions
\[
 B_p\pm(c_q-c_p)\subset B_q.
 \tag{2}
\]
Iterating along a partition allows all signed sums of the successive center increments as translations from the first centered set into the last. Rounding to target zero by (1), fine partitions and uniform continuity of \(c\) give shifts tending to zero. Closedness gives the non-strict result.

For strict inclusion it is important to keep an initial collar fixed while rounding the **rest** of the partition. Fix \(s<t\). Let \(V=\operatorname{span}\{c_q-c_p:s\le p<q\le t\}\). Choose finitely many anchor times \(s<b_0<\dots<b_\ell<t\) whose consecutive center increments \(v_i=c_{b_i}-c_{b_{i-1}}\) span \(V\). Such times exist because the interior increments already span \(V\) by continuity and finite dimensionality; sorting endpoints of any finite spanning list gives a chain. The sum of segments \(Z=\sum_i[-v_i,v_i]\) contains a neighborhood of zero relative to \(V\) (a basis subset suffices). If \(V=\{0\}\) the original strict inclusion already has fixed centers, so suppose otherwise.

Choose \(s<b<b_0\) so close to \(s\) that \(c_b-c_s\in Z\). Keep \([s,b]\) as a single step. For some \(\rho>0\),
\[
 B_s+\rho B^d-(c_b-c_s)\subset B_b
\]
by the original strict inclusion and compactness (here \(B^d\) is the closed Euclidean unit ball). Fix a fractional coefficient on each anchor interval representing \(c_b-c_s\) as an element of \(Z\). Subdivide \([b,t]\) arbitrarily finely including the anchor endpoints. Assign each subinterval the coefficient of its anchor interval, or zero outside the anchor intervals; the fractional sum of increments is exactly \(c_b-c_s\). Apply (1) on the subdivided part, so the rounded signed sum converges to \(c_b-c_s\). Iterating (2) after the fixed first step shows \(B_s+\rho B^d\), translated by the corresponding residual tending to zero, is contained in \(B_t\). Pass to the limit by closedness. Thus \(B_s+\rho B^d\subset B_t\), which is strict interior inclusion.

## 3. Common compact group version

Let \(G\le O(d)\) be compact with no common fixed vector, and require each \(B_p=A_p-c_p\) to be \(G\)-invariant. With \(v=c_q-c_p\), (2) now allows the translation \(-g v\) for every \(g\in G\). Its orbit convex hull \(Z(v)=\operatorname{conv}(-Gv)\) contains zero in its relative interior: Haar averaging gives zero, and any linear functional nonnegative on the whole orbit and zero on its average vanishes on the orbit. Use the span of all orbit increments in the anchor construction, and use \(\sum_i Z(v_i)\) in place of the sum of segments. The sum contains a neighborhood of zero in that span (each summand has a relative neighborhood). A finite convex combination from each anchor orbit representing the target can again be used with the same group elements and coefficients along all subincrements of that interval. Use a finite Haar-average replacement (Carathéodory) giving average zero outside the anchor intervals.

For completeness, (1) in this setting is replaced by grouped rounding. With the finitely many allowed vectors \(w_{ik}\in-Gv_i\) for each row \(i\), take an extreme point of the polytope of nonnegative weights with \(\sum_k a_{ik}=1\) and \(\sum_{ik}a_{ik}w_{ik}=w\). It has at most \(m+d\) positive coordinates, by the rank bound on these equality constraints, so at most \(d\) rows contain multiple choices. Select a single allowed vector in each such row, moving the total by at most \(2d\max_i\|v_i\|\). This is enough to repeat both proofs, with the identity group element in the fixed first step, giving the shift \(-(c_b-c_s)\). For an order-continuous nest the requisite center continuity also follows by applying the continuous Steiner point to \(\operatorname{conv}A_t\): it is fixed by the affine group and hence must equal \(c_t\). The elementary compactness argument for the maxima above applies in every direction, and the support functions have a common Lipschitz bound on the unit sphere, so their direction-wise continuity is uniform. Alternatively one can assume continuous \(c_t\) directly as in the theorem.