# General height subspaces: a low-rank-of-the-quotient reduction for Kalai's face bound

The unconditional regime is height-space dimension at most four, while the actual section dimension can be arbitrarily large. For cubes this means an arbitrary-rank cut matrix whose nonzero columns use at most rank plus four projective directions. This does not claim general codimension two or the full conjecture.

## 1. Statement

Let \((K_i,t_i)\), \(1\le i\le r\), be full-dimensional origin-symmetric polytopes with nonzero linear heights. Assume their faces admit the [mixed height decomposition](kalai-two-level-section-product.md): cyclic triples with opposite successive extremes and symmetric-range singleton leftovers. This includes all linear heights on Hanner factors by Wu–Peng, and the prescribed heights on product/free-sum expressions of arbitrary two-level factors and Hanner factors. Write \(s\) for the number of nonempty faces, whole included.

Given a linear \(V\subset\mathbb R^r\) of dimension \(d\), take
\[
 P_V=\{(x_i)\in\prod_i K_i:\ (t_1(x_1),\ldots,t_r(x_r))\in V\}.
\]
Suppose that, for every \(I\subseteq[r]\), the linear subspace \(V_I=V\cap\{z_i=0:i\in I\}\), viewed in the remaining coordinates, meets every positive-width centered box in a polytope with at least \(3^{\dim V_I}\) nonempty faces. Then
\[
 s(P_V)\ \ge\ 3^{d-r}\prod_i s(K_i).
\]
Its dimension is \(\sum_i\dim K_i-r+d\) because the joint height map is onto and 0 is interior to the parent product. Thus \(P_V\) satisfies Kalai if the factors do. The hypothesis on centered boxes holds automatically for \(d\le4\), by [Sanyal–Werner–Ziegler, Theorem 1.1](https://arxiv.org/pdf/0708.3661#page=2) (including the trivial zero-dimensional case).

**Cube consequence.** If the nonzero columns of a rank-\(k\) matrix \(A\) lie on at most \(k+4\) projective lines, then \([-1,1]^n\cap\ker A\) has at least \(3^{n-k}\) nonempty faces. Group the coordinates by line, choose one nonzero representative per line, and absorb each column's signed scalar multiple into the linear height on its block cube. The heights lie in the kernel of the representative matrix, a space of dimension \(d=r-k\le4\). Zero columns are unchanged segment factors. In particular every rank-two cut with at most six projective column directions is covered, with no restriction on weights, multiplicities or boundary coincidences.

## 2. Interval ensembles and the six-label reduction

For each face use the image of its relative interior under height: its open extreme interval, or its singleton if constant. To each triple add its antipodes, forming a six-labelled ensemble at weight \(1/2\); for each symmetric-range leftover use its singleton ensemble and the antipodal singleton, also each at weight \(1/2\). This averages the original partition with its antipodal image, giving total weight 1 to each actual face, with all labels counted even if values or faces coincide.

On fixed ensembles, count the labelled tuples of relative height ranges whose product meets \(V\). Summing those counts with the ensemble weights counts the faces of \(P_V\): product relative interiors give precisely the selected product ranges; a face of a section corresponds uniquely to an ambient face whose relint meets the section. For the latter, restrict the ambient facet inequalities to the section: each minimal face through a point is described by all tight rows, including redundant ones; the same tight rows give its unique containing ambient relative interior.

A six-label ensemble arising from a triple has ranges given by \([q_j,-q_\ell]\) for \(j\ne\ell\), made open at unequal ends and otherwise singleton, where \(q_j+q_\ell\le0\) for distinct indices. The classification below is exhaustive.

* If the \(q\)'s are all strictly negative, all six intervals contain a small symmetric closed interval. Divide their labels into two arbitrary lists of three. Each list serves as the three face states of this small centered interval: lower endpoint, interior, upper endpoint. “Serves” means the image of each state is contained in the assigned labelled range.
* If exactly one \(q\) is zero and the others are negative, two ranges spread across zero, two are strictly negative ending at zero, and two are strictly positive starting at zero. These give two ternary copies of a sufficiently small centered interval.
* If exactly two \(q\)'s are zero and the third is negative, the labels are two copies each of \((-b,0),\{0\},(0,b)\) for \(b>0\). Retain this **sign coordinate**, to be handled simultaneously with the other such coordinates in §3.
* If all three \(q\)'s vanish, constrain this coordinate to zero; then all six labels are available.
* Otherwise \(q=(a,-b,-c)\) with \(a>0,\ b,c\ge a\). If \(b,c>a\), choose \(w\) between \(a\) and \(\min(b,c)\); the two across-zero, two positive and two negative intervals give two ternary copies of \([-w,w]\). If \(b=c=a\), use \(w=a\), with both edge states represented by point ranges. In the case \(b=a<c\) (the other case is symmetric), split the six intervals into two ternary lists:
\[
    \{-a\},\ (-a,c),\ (a,c), \qquad
    (-c,-a),\ (-c,a),\ \{a\}.
\]
The first serves the face states of \([-a,a+\varepsilon]\) and the second those of \([-a-\varepsilon,a]\) for arbitrarily small \(\varepsilon>0\). Both intervals converge to the same centered interval, even though neither list need serve all its limiting face states at \(\varepsilon=0\).

For a singleton ensemble, constrain the coordinate to zero, which it always contains. Thus, for any fixed selection of ensembles, each coordinate is forced to zero, is a sign coordinate, or serves two ternary boxes with common centered limit. This explicitly handles coincident critical heights, and does not replace the input height functionals by generic ones.

## 3. Count with sign coordinates and translated fibres

Let \(p\) of the r selected ensembles be singleton groups. Let \(q\) other groups be six-label groups all of whose ranges are \(\{0\}\). Set these \(p+q\) coordinates to zero and let \(V_0\) be the resulting subspace; \(\dim V_0\ge d-p-q\). The labels on these axes give \(6^q\) choices.

Let \(S\) be the set of sign coordinates, of size \(j\). The projection of \(V_0\) onto \(S\) has some rank \(k\), and at least \(3^k\) distinct coordinate sign patterns occur there (including all ties). Indeed choose k coordinate forms independent on the projection, so they identify it with \(\mathbb R^k\); every sign choice on these k coordinates is realized, and different ones extend to different full sign patterns. A representative \(z_S\) for each pattern can be chosen arbitrarily close to zero by positive scaling. For small enough \(z_S\) each sign coordinate gives two different range labels containing its selected value. These \(2^j\) choices are disjoint between different sign patterns.

For the other \(r-p-q-j\) coordinates, choose one ternary copy per axis. The resulting product box has a positive-width centered limit as all asymmetries tend to zero. At fixed \(z_S\) the fibre of \(V_0\) is an affine translate of \(W=(V_0)_S\), projected to those remaining coordinates, of dimension \(\dim V_0-k\). Lift \(z_S\) using any fixed linear right inverse of the projection. Thus as the representative tends to zero the translate tends to zero. After translating back to \(W\), intersection with the box is a bounded polytope with fixed inequality normals, and right-hand sides tending to those of the centered limiting box. All right-hand sides are strictly positive at the limit (writing the lower bounds as opposite normals). Consequently these intersections are full-dimensional in \(W\) for small parameters and converge in Hausdorff distance: they lie between \((1-\eta)\) and \((1+\eta)\) times the central intersection, with \(\eta\to0\), by comparing right-hand side ratios.

By the small-deformation lemma below and the hypothesis on \(V_I\), each such box has at least \(3^{\dim V_0-k}\) nonempty fibre-section faces for sufficiently small parameters. There are finitely many sign patterns and box list choices, so choose the perturbations simultaneously small enough. Each face comes from a distinct product of ternary box states and hence gives distinct available labels from the prescribed lists; different lists on any axis use disjoint labels. The count from sections, sign patterns and the forced coordinates is therefore at least
\[
 6^q\,3^k\,2^j\,2^{r-p-q-j}\,3^{\dim V_0-k}
 = 2^{r-p}3^{q+\dim V_0}
 \ \ge\ 2^{r-p}3^{d-p}
 = 3^{d-r}6^{r-p}.
\]
The last \(6^{r-p}\) is the total Cartesian size of the selected ensembles. Multiplying by the ensemble weights and summing proves the theorem.

**Fixed-normal deformation lemma.** Let \(Q=\{x:A x\le b\}\) be bounded and full-dimensional in its fixed ambient space, with no identically zero binding row. If \(b_n\to b\) and \(Q_n=\{x:Ax\le b_n\}\) are full-dimensional perturbed polytopes, then for all sufficiently large n each face number of \(Q_n\) is at least the corresponding one of \(Q\). Here is a local proof. For a limiting \(k\)-face F take \(x\) in its relative interior and let \(I\) be the tight rows. Their common kernel is the tangent space of F, of dimension k; take a transverse complementary linear space U. In a small closed cube about \(x\) in \(x+U\), all nonbinding inequalities stay strict under small perturbation. The tight-row cone in U is pointed and has a strictly feasible direction: project a vector from \(x\) to a full-dimensional interior point along the tangent space. Consequently there are feasible points near \(x\) in the perturbed local transverse cube. The sum of the tight-row functionals has unique maximum at \(x\) on the limiting transverse intersection (all its summands must be tight and they cut out \(x\) in \(x+U\)). Thus any optimizer on the perturbed local intersections tends to \(x\). Choose a vertex optimizer; for large n it is interior to the transverse cube and has tight rows of rank \(\dim U\), all from \(I\). Its minimal face in \(Q_n\) is a \(k\)-face. Two distinct limiting \(k\)-faces cannot receive the same perturbed face infinitely often: pass to a common fixed active set along a subsequence. Its limiting common hyperplanes have rank \(\dim U\) and define one face of \(Q\) of dimension at most k containing both alleged limiting \(k\)-faces. The whole face and dimension zero cause no exception. This proves the claimed persistence.

## 4. Relation to the previous section results

[Wu–Peng, §§2–3](https://hexagonmath.org/pdf/2611.01416v1#page=3) provide the input triples for Hanner factors and their one-hyperplane count. The six-label construction here treats several height equations by ordinary box faces, sign patterns and small asymmetric translations, not by successively applying that rank-one result. It also recovers the [common-height result](kalai-common-heights.md) from the automatic \(d=1\) case. Without a bound on the height-space dimension or the centered-subcut hypothesis, the asserted reduction does not prove Kalai: if every factor is a segment, arbitrary central cube sections already represent every origin-symmetric polytope.
