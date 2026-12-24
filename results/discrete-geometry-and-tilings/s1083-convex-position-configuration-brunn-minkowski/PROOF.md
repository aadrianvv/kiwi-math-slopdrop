# A sharp Brunn–Minkowski inequality for the volume of convex-position configurations in the plane

For a planar convex body $K$ let $p_n(K)$ be the probability that $n$ iid uniform points of $K$ are all vertices of their convex hull. Denote the $2n$-dimensional volume of their labeled configuration space by
\[
                        J_n(K)=|K|^n p_n(K).
\]

**Theorem.** For $n\ge3$, planar convex bodies $K,L$ and $0<t<1$,
\[
 J_n((1-t)K+tL)^{1/(2n)}
 \ \ge\ (1-t)J_n(K)^{1/(2n)}+t J_n(L)^{1/(2n)}.
\]
Equality holds precisely when $K,L$ are translates of positive dilates of one another.

This statement concerns the unnormalized volume, not concavity of the probability itself. At $n=3$ it is ordinary planar Brunn–Minkowski. The approach is inspired by the edge-vector constructions in Valtr (1995, 1996) and [Morin](https://arxiv.org/abs/2410.11706), in particular the latter's parallel circumscribed polygons and full-sided densities in §2. We use arbitrary planar bodies and a convex lift of the entire configuration volume.

## 1. Sorted edges

Let $E=\{e=(e_1,\ldots,e_n)\in(\mathbb R^2)^n:\sum_i e_i=0\}$, with Lebesgue measure $de=de_1\cdots de_{n-1}$, the last vector being determined. Permutations preserve this measure: a swap with the last vector has absolute determinant one. Sorting the nonzero vectors by increasing angle and concatenating them gives the oriented boundary of a convex polygon $P(e)$, determined up to translation. Co-directed ties are immaterial. A collinear list gives the segment traversed in both directions and the all-zero list a point. Convexity follows since, from any directed edge, cross products with the successive cyclically ordered edges are first nonnegative then nonpositive and their total is zero, so the partial sums stay on the left of the edge.

Write
\[
 B_K(e)=|K\ominus P(e)|,\qquad K\ominus P=\{v:v+P\subset K\}.
\]
The volume formula is
\[
                           J_n(K)=\int_E B_K(e)\,de.                 \tag{1}
\]
Indeed, apart from a null set there is a unique order of the sample points that traces a counterclockwise convex polygon starting at the tail of the first edge in a fixed angular order. The change to this starting point and the first $n-1$ successive edge vectors has absolute determinant one. The last edge closes the polygon. Integration in the starting point gives $B_K$. The factor $n!$ restoring the labels cancels the factor $1/n!$ from restricting to one angular sector of the permutation-invariant edge integral. This is for $n\ge3$; coincidences, collinearities and angular cut ties are null.

## 2. A translative triangle inequality

For $e,f\in E$ one has
\[
                         P(e+f)\subset_{\mathrm{tr}} P(e)+P(f),     \tag{2}
\]
where the containment permits a translation. For a test polygon $D$ write $h_D$ for its support function, $R$ for the clockwise quarter-turn, and $V$ for mixed area with $V(D,D)=|D|$. Then
\[
                         2V(D,P(e))=\sum_i h_D(Re_i).
\]
This is the planar mixed-area formula, equivalently the first derivative of $|P(e)+sD|$ at zero from the edge strips. It includes a segment, where the two long sides contribute its length times the width of $D$ in their common normal direction. By sublinearity and symmetry of mixed area this yields $V(D,P(e+f))\le V(D,P(e)+P(f))$.

For completeness, such inequalities for all polygons and segments imply translative containment. For polytopes $U,W$ with $W$ full dimensional, write $W$ as the intersection of its supporting halfplanes at outer unit normals $u_j$. If the system
\[
                         u_j\cdot v\le h_W(u_j)-h_U(u_j)
\]
is infeasible, Farkas's lemma supplies nonnegative $\lambda_j$ with $\sum_j\lambda_j u_j=0$ and $\sum_j\lambda_j(h_W-h_U)(u_j)<0$. Sorting the rotated edge vectors $R^{-1}(\lambda_j u_j)$ gives a polygon or a segment $D$ contradicting $V(D,U)\le V(D,W)$. A lower-dimensional $W$ can first be enlarged by a small square and then treated by compactness of the translating vectors. This proves (2). In particular $P$ is continuous up to translation: by (2) in both directions, the translative Hausdorff distance between $P(e)$ and $P(f)$ tends to zero as $\sum_i|e_i-f_i|\to0$ (one can also use sorted partial sums and subsequences).

## 3. The convex lift and strictness

Let $D_K=\{e\in E:K\ominus P(e)\ne\varnothing\}$, and define
\[
 \mathcal L_n(K)=\{(e,z)\in E\times\mathbb R^2:
                     e\in D_K,\quad \pi|z|^2\le B_K(e)\}.
\]
It is bounded since every feasible edge has length at most $\operatorname{diam}K$. It is closed: on a converging sequence of feasible edge tuples, choose bounded representatives of their polygons converging to a representative of the limit. The eroded sets are uniformly bounded, and every Hausdorff subsequential limit is contained in the corresponding erosion at the limit. Thus feasibility is closed and $B_K$ is upper semicontinuous there. It has interior by considering tiny edge tuples and a disk contained in $K$.

By (2) and homogeneity, for feasible $e\in D_K,f\in D_L$, the erosion for $(1-t)e+tf$ in $(1-t)K+tL$ contains a translate of
\[
                   (1-t)(K\ominus P(e))+t(L\ominus P(f)).
\]
Planar Brunn–Minkowski therefore implies
\[
        (1-t)\mathcal L_n(K)+t\mathcal L_n(L)
                         \subseteq\mathcal L_n((1-t)K+tL).          \tag{3}
\]
In particular each lift is convex by taking $K=L$. Its volume in the stated linear coordinates is $J_n(K)$ by (1), so ordinary Brunn–Minkowski in dimension $2n$ proves the theorem's inequality.

Equality requires equality for the two lifts in Brunn–Minkowski, hence the lifts are homothetic. Each has centroid zero by permutation invariance in $E$ and reflection in $z$; a permutation-invariant vector in $E$ is zero. Thus, after rescaling one input by its positive homothety ratio, the lifts coincide. Their projections $D_K,D_L$ then coincide. Every triangle in $K$ fits in $L$ after translation, by taking its three directed edges padded by $n-3$ zeros. The same holds for degenerate triangles. Consequently every three sets in the compact convex family $\{L-x:x\in K\}$ intersect. Helly's theorem and compactness give one common translation taking $K$ into $L$. By symmetry the reverse holds as well, so they are translates. Conversely homothetic inputs give equality by homogeneity and translation invariance.

The argument does not compare the ratio $J_n(K)/|K|^n$ to its value for the triangle.
