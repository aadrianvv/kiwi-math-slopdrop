# Three common piercing points after one color deletion for affine-regular hexagonal difference bodies

18 December 2026. Joint same-package continuation of the three-direction boundary partition and affine-regular two-color lemmas. Proof draft awaiting independent cold review.

**Theorem.** Let \(C\) be a planar convex body such that \(C-C\) is an affine-regular hexagon; this includes every triangle and every Minkowski interpolation of a triangle with its reflection. For **any** finite number \(n\ge2\) of nonempty finite families of translates of \(C\) meeting pairwise across colors, there is one color whose removal leaves a union pierced by the **same three points**. This proves [Jerónimo-Castro–Magazinov–Soberón’s 2015 Conjecture 1.5](https://arxiv.org/html/1310.4714v3#S1) for this shape class, not for arbitrary planar bodies.

For a polygon with at most three edge directions, not necessarily the affine-regular difference-body subclass, the same conclusion holds whenever no color owns the two union extrema in more than one of the directions in which the union's width exceeds the body's width. The directions in this sentence are the three coordinate normals defined below.

## 1. Threshold boxes

Put \(K=-C\). Piercing \(C+x\) at \(p\) is equivalent to covering \(x\) by \(p+K\). Use three pairwise nonparallel linear functionals normal to the edge directions (add a redundant direction for a parallelogram), scaled with signs so their sum is zero. These identify the translation vectors with points of \(V=\{\sum_j x_j=0\}\). The shape \(K\) is the exact slice of its coordinate-extremal box. Also \(K-K\) is the slice of \(\{|x_j|\le k_j\}\), where \(k_j>0\) are the coordinate widths of \(K\). Indeed exposed faces of Minkowski sums are sums of exposed faces, so the sum introduces no other edge normals. If the hypothesis is given for a general body by its difference body, the polytope assertion follows because \(h_K+h_{-K}\) is linear on each cone of the polytope fan: convexity forces the two summands themselves to be linear there. In the affine-regular case choose the normal coordinates of a regular model hexagon and rescale, so \(k_1=k_2=k_3=1\).

Write \(a=-\sum_j\min_K x_j\), \(b=\sum_j\max_Kx_j\). Then \(a+b=k_1+k_2+k_3\) and \(a,b\ge\max_j k_j\), by the zero coordinate sum at each extremal point. Translate the coordinate origin to the three global minima of the vector union, so the new nonnegative coordinates \(y_j\) lie on a plane \(\sum y_j=S\). In these coordinates a translate of \(K\) is exactly a box slice
\[
 t_j\le y_j\le t_j+k_j,\qquad \sum_j t_j=T:=S-a .
 \tag{1}
\]
A nonempty set \(Y\) on the plane fits in such a box slice if and only if its coordinate widths are at most \(k_j\) and
\[
 \sum_j\max_Y y_j-\sum_j k_j\ \le T\ \le\sum_j\min_Y y_j .
 \tag{2}
\]
This follows by summing the three nonempty admissible intervals for \(t_j\), namely \([\max_Y y_j-k_j,\min_Y y_j]\).

Cross-color differences in coordinate \(j\) have absolute value at most \(k_j\). Write \(e_j=(W_j-k_j)_+\), where \(W_j\) is the union width. Thus \(0\le y_j\le k_j+e_j\); for \(e_j=0\) these bounds may be padded on the upper side. If \(e_j>0\), all points attaining either union extremum belong to one unique common color, the owner of direction \(j\). Every other color has \(e_j\le y_j\le k_j\), by comparison against the owner's two extremes.

## 2. The common three-cover lemma at equal widths

In the normalized equal-width case, a finite set whose three coordinate widths sum to at most 3 is covered by three translates of \(K\). For clarity we recall the short boundary argument from the preceding notes. Enlarge the set to its exact box slice \(H\), preserving the widths. If \(H\) is a point or segment, its length in the \(K-K\) norm is at most \(3/2\), since in \(V\) the maximum absolute coordinate is half the sum of the absolute coordinates. A maximal chord of \(K\) in the segment direction has length 1 in this norm, by the definition of \(K-K\). So two copies suffice.

Otherwise give \(\partial H\) the arclength for \(\|v\|=\sum_j |v_j|/2=\max_j|v_j|\); its length is the sum of the widths, at most 3, by convex boundary variation. Mark three equally spaced boundary points and assign to them the three coordinates in reverse cyclic order to that of the six coordinate-level rays (the labels of those rays repeat after three). Rotating the marks gives continuous choices for their respective chosen coordinates, whose sum has average zero by the plane equation and uniform boundary traversal. At a zero of that sum, the three chosen coordinates give a point \(o\in H\), since each lies in the box interval.

For interior \(o\), angular direction around it traverses the boundary once. Between consecutive marks the angular ray label advances by \(2\) modulo \(3\); the three positive advances add to 6, so each is exactly 2 and every arc meets every level line through \(o\). For boundary \(o\), the angular directions of other boundary points are nondecreasing on the boundary minus \(o\) in a supporting semicircle. If no mark equaled \(o\), the two forward gaps between the three marks in that semicircle would each use at least two ray steps, impossible in a semicircle of three steps. Consequently one mark is \(o\); its adjacent arcs contain all levels at \(o\), and the opposite arc advances two ray steps within the semicircle and also meets all levels.

Each of the three arcs has length at most 1, so its coordinate widths are at most 1. The sum of the positive coordinate variations, and also the sum of the negative variations, equals its length by the zero coordinate sum. Starting from any one point on the arc, this shows its minimum and maximum extent sums relative to \(V\) are both at most \(1\le a,b\). Adding \(o\) and taking the convex hull does not change any coordinate extremum because its levels meet the arc. Hence each such cone fits one translate by (1)–(2), and the three cones cover \(H\).

In particular, if an owner contributes at least half of the total excess \(E=\sum_j e_j\), delete it. Each of its owned widths falls from \(1+e_j\) to at most \(1-e_j\), and other widths cannot increase. The remaining total width is at most \(3+E-2\sum_{\text{its directions}}e_j\le3\). If \(E=0\), any deletion also works. Otherwise failure of this reduction requires all three positive excesses to have distinct owners, in which case the argument below applies.

## 3. Three-cover after deleting the largest distinct owner, including unequal widths

Assume the positive-excess directions have distinct owners. With no excess, or with only one positive excess, delete any color in the first case or the sole owner in the second. The remaining vector set has all widths at most \(k_j\), so its difference set is in \(K-K\); [Karasev’s monochromatic theorem (2000), Theorem 2 and its remark](https://link.springer.com/content/pdf/10.1007/s004540010040.pdf#page=2) covers it by three translates of \(K\).

For two or three positive excesses relabel coordinates so \(0\le e_1\le e_2\le e_3\), and delete the owner of direction 3. Let \(Y\) be the remaining union. All its points have \(y_3\in[e_3,k_3]\) and have at most one coordinate outside its middle interval \([e_i,k_i]\). Indeed the possible exceptional coordinate of a point is the unique direction its color owns. Also, from the deleted owner's low and high endpoints in coordinate 3, respectively,
\[
 S\le k_1+k_2,\qquad S\ge k_3+E.
 \tag{3}
\]
At either endpoint the other coordinates lie in their middle intervals (if \(e_1=0\) use the padded bounds). These estimates yield \(T\le\min(k_1,k_2)\). Reflecting via \(y_j\mapsto k_j+e_j-y_j\) replaces \(K\) by \(-K\), \(S\) by \(\sum k_j+E-S\), \(a\) by \(b\), and \(T\) by \(E-T\); (3) and all the middle-interval properties are preserved. We can therefore assume \(T\ge E/2\), still with \(T\le\min(k_1,k_2)\).

**Middle threshold.** If \(T\le E-e_2\), the two vectors
\[
 (0,e_2,T-e_2),\qquad (e_1,0,T-e_1)
\]
are in \(\prod_i[0,e_i]\) and have sum \(T\); here \(T\ge E/2\ge e_2\). Each contains all middle intervals. If a point protrudes below coordinate \(i=1,2\)'s middle interval, choose the vector with \(t_i=0\); if it protrudes above it, choose the vector with \(t_i=e_i\). No point has two protrusions, so the two translates cover \(Y\).

**High threshold I, \(E-e_2<T\le E\).** Here \(T>e_1+e_3\ge e_1+e_2\). Use the central vector \((e_1,e_2,T-e_1-e_2)\); its third coordinate is in \([0,e_3]\). No point exceeds an upper bound of this box or is below its third lower bound, so only the two possible flaps \(y_i<e_i\), \(i=1,2\), remain. For such a flap, writing \(j\) for the other of 1 and 2, its coordinate widths are bounded by \(k_i,k_j,k_3\): \(y_i\) lies between 0 and \(e_i\le T\le k_i\), \(y_3\in[e_3,k_3]\), and
\(y_j\ge S-e_i-k_3\ge T-e_i\), with \(y_j\le k_j+e_j\) and \(T\ge e_i+e_j\). Its summed minima are at least \(T-e_i+e_3\ge T\), and its summed maxima minus \(\sum k_j\) at most \(e_i+e_j-k_i\le T\). By (2) each nonempty flap fits in one translate.

**High threshold II, \(T>E\).** Put \(s=T-E>0\); use the central vector
\((e_1+s/2,e_2+s/2,e_3)\). Once more only the two lower flaps remain, now \(y_i<t_i=e_i+s/2\). The inequalities \(y_3\le k_3\), \(y_j\le k_j+e_j\), and \(\sum y=S\) give on the \(i\)-th flap
\[
 y_j\ge a-k_3+e_j+e_3+s/2,\qquad
 y_3\ge a-k_j+e_3+s/2 .
\]
Since \(a\ge k_j,k_3\), their width bounds follow from \(0\le y_i<t_i\le T\le k_i\), \(y_j\le k_j+e_j\), and \(y_3\le k_3\). The sum of minima is at least \(T+(e_3-e_i)+(2a-k_j-k_3)\ge T\). The sum of maxima minus \(\sum k_j\) is at most \(t_i+e_j-k_i\le T\). Criterion (2) again gives one translate for each nonempty flap.

Thus explicit threshold boxes cover \(Y\) by at most three common translates in every case and recover the three piercing points after undoing the coordinates. For the affine-regular case §2 handled every failure of distinct ownership, proving the all-color theorem.

**Priority and limits.** The 2015 Theorem 1.3 is the weaker one-of-three triangle theorem, not the all-but-one conjecture in this class. [Gomez-Navarro–Roldán-Pensado 2025, Theorem 2.1](https://arxiv.org/html/2305.16760v2#S2) gives two colors for constant-width and near-disk shapes; [Martínez-Sandoval–Roldán-Pensado 2024, Theorem 3](https://arxiv.org/html/2307.07714v2#S1) gives four points for all-but-one in arbitrary shape. The November 2026 seminar describes unspecified progress on the original three-color question; no exact overlap for the stronger all-but-one theorem was found in targeted primary/public searches. Beyond affine-regular difference bodies, §3 is explicitly a distinct-owner theorem, not a general three-direction all-but-one result.
