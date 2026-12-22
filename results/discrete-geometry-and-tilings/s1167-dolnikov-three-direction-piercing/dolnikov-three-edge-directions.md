# Dol'nikov’s three-color conjecture for polygons with three edge directions

**Theorem.** Let \(C\) be a planar convex polygon with nonempty interior and at most three unoriented edge directions. Suppose three finite nonempty families of its translates have the property that any two translates of different colors intersect. One color can be pierced by three points. Thus the original three-color Dol'nikov conjecture holds whenever the difference body \(C-C\) is a centrally symmetric parallelogram or hexagon, including all trapezoids and nonsymmetric polygons with the stated edge directions. This does not assert the all-but-one strengthening or a two-color assertion.

## 1. Coordinate model and reduction

A Minkowski sum of polygons retains each outward edge normal of either summand: the exposed face is the sum of exposed faces; when one summand is a nontrivial edge, so is the sum, and a pair of exposed vertices creates no edge. Thus the difference body description is equivalent to the three-unoriented-directions hypothesis. Also put \(K=-C\). A point \(p\) pierces \(C+x\) precisely when \(x\in p+K\). Let \(X_1,X_2,X_3\) be the finite translation vector sets. The cross-intersection hypothesis is
\[
X_i-X_j\subset K-K \qquad (i\ne j).
\tag{1}
\]

Choose three distinct linear coordinate directions (add a redundant one if only two are needed). Since their functionals are pairwise nonproportional, one may rescale them by nonzero signed constants so their sum vanishes identically. They give a linear isomorphism to \(V=\{x\in\mathbb R^3:\sum_j x_j=0\}\). The polygon \(K\) is then an exact box slice, given by its coordinate minima \(m_j\) and maxima \(M_j\): all its defining facet halfplanes occur among these six halfplanes. Write \(k_j=M_j-m_j\), indexed so \(0<k_1\le k_2\le k_3\). Because \(x_3=-x_1-x_2\), we have \(k_3\le k_1+k_2\). For every bounded nonempty \(Y\subset V\) define
\[
a(Y)=-\sum_j\inf_{y\in Y} y_j,\qquad b(Y)=\sum_j\sup_{y\in Y}y_j .
\]
One has \(a(K),b(K)\ge k_3\): for each coordinate \(j\), \(M_j\le-\sum_{q\ne j}m_q\) and \(m_j\ge-\sum_{q\ne j}M_q\). Both follow from the plane equation at the respective support points.

**Exact translation criterion.** The set \(Y\) fits in one translate of \(K\) if and only if its coordinate widths are at most \(k_j\), \(a(Y)\le a(K)\) and \(b(Y)\le b(K)\). Indeed, admissible coordinates for a translation \(z\) are precisely \(\sup_Y y_j-M_j\le z_j\le\inf_Y y_j-m_j\). The intervals are nonempty under the width conditions; their summed interval contains zero by the two extent conditions, so one may take \(z\in V\).

We will also use
\[
K-K=\{y\in V: |y_j|\le k_j\ \hbox{for }j=1,2,3\}. \tag{2}
\]
Every exposed edge direction of \(K-K\) is one of the defining ones as above. Its widths in an oriented coordinate are the symmetric bounds \(\pm k_j\), giving the identity, including redundant directions.

If some \(X_r\) has all widths at most \(k_j\), (2) implies \(X_r-X_r\subset K-K\). Then [Karasev 2000, Theorem 2 and its following Remark](https://link.springer.com/content/pdf/10.1007/s004540010040.pdf#page=2) give a three-translate cover by \(K\), as required. Hence assume each color is strictly wide in at least one coordinate. For any coordinate \(j\) and any different colors, the sum of their two widths is \(\le2k_j\): the two oppositely ordered cross endpoint differences in that coordinate are each \(\le k_j\) by (1), and add to the sum of widths. In particular, no two colors are wide in the same coordinate. Relabel the colors so color \(i\) is wide precisely in coordinate \(i\). Write its own wide width as \(k_i+e_i\), with \(e_i>0\), and put \(E=e_1+e_2+e_3\). For color \(i\) write the remaining widths \(h_j\) as \(h_j\le k_j-e_j\) for \(j\ne i\).

## 2. The boundary partition lemma

Let \(H\subset V\) be any full-dimensional box slice, equipped with any norm-arclength on its boundary. There is a point \(o\in H\) and a cyclic partition of \(\partial H\) into three closed arcs of equal norm length, each of which intersects each of the three coordinate level lines through \(o\).

Proof. Write \(L\) for the boundary length. The six oriented rays of the three coordinate level lines occur in a repeated cyclic order of their labels, the label at distance three being the same. Put three marks on \(\partial H\) at arclengths \(s,s+L/3,s+2L/3\), where \(s\) is read modulo \(L\). Assign them the three coordinate labels in **reverse** cyclic order to that of the rays. For each label \(j\), take \(o_j(s)\) to be coordinate \(j\) of its assigned mark. Each individual mark traverses the boundary uniformly in norm-arclength as \(s\) rotates. Thus \(\sum_j o_j(s)\) has average zero by the plane equation and is continuous, giving one \(s\) with sum zero. Each coordinate also lies in the corresponding box interval, so this \(o=(o_j)\) lies in the exact box slice \(H\).

If \(o\) is interior, angular direction about \(o\) traverses the boundary cyclically once. Distinct marks, lying on their respective labeled rays, must jump between these six rays by a positive number of steps congruent to 2 modulo 3, due to reversed label order. The three jumps sum to 6; each is exactly two. Each intervening arc therefore crosses the ray of the remaining coordinate line and also meets the two endpoint lines. If \(o\) is on the boundary, the directions of points other than \(o\) lie in a closed semicircle. On the boundary minus \(o\) their angular direction is continuous and nondecreasing within that semicircle: for each counterclockwise edge, \(o\) lies on its left, so the derivative of the polar angle along the edge is nonnegative. If no mark equaled \(o\), their cyclic angular labels would again require three two-step jumps; their three rays cannot fit in a semicircle, as any three successive ray steps have angle \(\pi\). Thus precisely one mark is \(o\). The arcs adjacent to that mark already intersect all three lines. On the opposite arc the angular motion is contained in a semicircle; the reversed order of its two endpoint labels forces exactly two ray steps, since five steps have angle \(>\pi\). It too meets the third line. This proves the lemma, including endpoints on edges and vertices.

## 3. Weighted perimeter and three translates

For each color \(i\), let \(H_i\) be the exact coordinate box slice defined by the extrema of \(X_i\); it has the same extrema because it contains \(X_i\) and is defined by those bounds. If one \(H_i\) is a segment or point, its set \(X_i\) is in \(x+(K-K)\) for any point \(x\) of a different color by (1). Its two extremes thus have difference in \(2(K-K)\). The maximal length of a chord of \(K\) parallel to this segment equals the corresponding radial distance in \(K-K\), directly from the definition of a difference body. Hence at most two translates of that maximal chord, and therefore of \(K\), cover \(H_i\). We may assume each \(H_i\) has interior in \(V\).

For color \(i\) equip \(V\) with norm
\[
\|v\|^{(i)}=\max\left\{\frac{\sum_j|v_j|}{2k_3},\ \frac{|v_i|}{k_i}\right\}.
\]
For an edge of \(H_i\) on which coordinate \(r\) is constant, the other two coordinates change by opposite increments of a common absolute size. Write \(B_r\) for the sum of these sizes over edges with constant coordinate \(r\). The total variation of coordinate \(j\) around a convex polygon with width \(h_j\) is \(2h_j=\sum_{r\ne j}B_r\) (each of the boundary chains between extrema is monotone in that coordinate). Thus \(B_i=h_j+h_q-h_i\) and \(\sum_{r\ne i}B_r=2h_i\) for \(\{j,q\}=\{1,2,3\}\setminus\{i\}\). Edges with \(r=i\) have norm length their size divided by \(k_3\); all others have size divided by \(k_i\). Hence
\[
L_i=\ell^{(i)}(\partial H_i)=\frac{2h_i}{k_i}+\frac{h_j+h_q-h_i}{k_3}
 \le 2+\frac{2e_i}{k_i}+\frac{k_j+k_q-k_i-E}{k_3}. \tag{3}
\]
Here \(h_i=k_i+e_i\) is color \(i\)'s wide width. At least one \(i\) satisfies \(L_i\le3\). To see this, the upper bound in (3) is \(\le3\) provided
\[
e_i\le T_i:=\frac{k_i}{2k_3}\big(E+k_3-(k_1+k_2+k_3)+2k_i\big).
\]
For \(i=3\), \(T_3=(E+2k_3-k_1-k_2)/2\ge E/2\). If \(e_3>E/2\), then \(e_1+e_2<E/2\), whereas
\[
T_1+T_2=\frac{(k_1+k_2)E+(k_2-k_1)^2}{2k_3}\ge E/2
\]
by \(k_1+k_2\ge k_3\). This proves the assertion, even when one individual \(T_i\) is negative.

Choose this color and use §2 to partition its boundary into arcs \(A_1,A_2,A_3\) of norm length \(\le1\), with the three coordinate level lines through \(o\) each meeting every arc. Each arc has width \(\le k_i\) in coordinate \(i\) by the second term of the norm, and width \(\le k_j\) in the other coordinates as those are not wide for this color. Moreover along the arc, the sum of positive variations, and separately the sum of negative variations over the three coordinates, are both exactly \(\frac12\sum_j\operatorname{Var}(x_j)\), since every edge displacement has sum zero. With any fixed starting point (whose coordinate sum is zero), this bounds both \(a(A_s)\) and \(b(A_s)\), and by the first term of the norm is at most \(k_3\le \min\{a(K),b(K)\}\). As \(A_s\) meets every coordinate level line through \(o\), adjoining \(o\) and taking the convex hull does not change any coordinate extrema. Thus \(\operatorname{conv}(\{o\}\cup A_s)\) lies in one translate of \(K\) by the criterion. Every point of the convex \(H_i\) lies on a segment from \(o\) to a boundary point (also when \(o\) is on the boundary), so these three translates cover \(H_i\), and in particular \(X_i\). This proves the theorem.

## 4. Scope and priority

The original [Jerónimo-Castro–Magazinov–Soberón 2015 Conjecture 1.1](https://arxiv.org/html/1310.4714v3#S1), posed by Dol'nikov at Oberwolfach in 2011, asks exactly for three points for one of three cross-intersecting color classes, and their Theorems 1.2–1.3 prove it for centrally symmetric bodies and triangles. The width nonoverlap argument is already explicit in their triangle proof, Section 6. Their proof uses a different boundary arc construction for triangles and is credited; the reverse-coordinate equal-arclength partition (which guarantees a common point of the three covering copies) and its anisotropic width budget are the mechanisms here. [Gomez-Navarro–Roldán-Pensado 2025, Theorem 2.1](https://arxiv.org/html/2305.16760v2#S2) handles constant-width bodies and the stated near-disk Banach–Mazur regime already with two colors; [Martínez-Sandoval–Roldán-Pensado 2024, Theorem 3](https://arxiv.org/html/2307.07714v2#S1) proves four piercing points for the stronger all-but-one union and arbitrary shapes. Neither proves the three-point polygon class here. A [November 2026 seminar description](https://sci.u-szeged.hu/geometria-tanszek/fresh-news/kerekjarto-seminar-talk-261111) says the authors have further progress but gives no exact hypotheses; targeted searches and public Kiwi/Davis checks did not locate an exact published same three-direction theorem. Priority is provisional as always. No claim for polygons with more edge directions, arbitrary convex bodies, two families or the stronger all-but-one conclusion.
