# A single four-polytope is universal for affine hexagon sections

**Theorem.** The four-dimensional polytope
\[
 P=\{z\in\mathbb R^6_{\ge0}:\ \textstyle\sum_{i=1}^6z_i=1,\quad
                       z_3-z_4+z_5-z_6=0\}
\]
has, among its proper affine two-plane sections, an affine copy of every convex hexagon with six actual sides. It is the join of a square and a segment. Therefore
\[
                     A_f(2,5)=\xi_{a,f}(2,5)=4 .
\]
This answers both the four-or-five hexagon question and the equality question in [Klee, K22, printed p. 56](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=60), with the nearby print errors corrected by Grünbaum. Klee's [1960 Theorem 4.2 and the paragraph following it, p. 262](https://scispace.com/pdf/polyhedral-sections-of-convex-bodies-2v2fwu048d.pdf#page=20) already show the lower bound \(2(5+1)/3=4\) even for arbitrary compact convex bodies and explicitly ask the compact-body four-or-five problem. Here “proper” means that the plane meets the relative interior of the ambient body. We use the classical affine slack embedding (Davis, Klee's Proposition 4.1) but with one additional fixed slack relation eliminating a dimension. Targeted searches for this exact question and the square–segment join did not locate a prior solution, without certifying priority. The [all-side-count compact-body construction](klee-planar-polygon-universal-proper-section-dimensions.md) is distinct; no all-side-count polytope or similarity assertion is made here.

## 1. A covering of every convex hexagon by six interior-port triangles

Let \(u_1,\ldots,u_6\) be six extreme points in cyclic order of their convex hull. For each adjacent pair \(u_i,u_{i+1}\), delete that pair and let \(q_{i,i+1}\) be the intersection of the two diagonals of the remaining convex quadrilateral. Then every point in the interior of the hexagon belongs to the **strict interior** of at least one triangle \([u_i,u_{i+1},q_{i,i+1}]\).

To prove this, cut along \(L=[u_1,u_4]\), and consider the half quadrilateral \(u_1,u_2,u_3,u_4\). Its opposite side contains
\[
 x=q_{12}=(u_3u_5)\cap(u_4u_6),\quad
 y=q_{23}=(u_1u_5)\cap(u_4u_6),\quad
 z=q_{34}=(u_1u_5)\cap(u_2u_6),
\]
where each parenthesized pair denotes a segment. The intersections are interior to their respective segments, since the endpoints alternate around the hexagon. In fact \(x\) is strictly between \(u_4\) and \(y\): \(x\) lies on \((u_3,u_5)\) and hence on the same strict side of the line \(u_1u_5\) as \(u_3,u_4\). Likewise \(z\) is strictly between \(u_1\) and \(y\): \(z\) lies on \((u_2,u_6)\), on the same strict side of the line \(u_4u_6\) as \(u_2,u_1\). The point \(y\) belongs strictly to the other half of the hexagon, since \(y\in(u_4,u_6)\).

Use \(L\) oriented from \(u_1\) to \(u_4\). Write \(b_x,b_y\) for the intersections of \(L\) with \([u_2,x],[u_2,y]\), and \(c_z,c_y\) for the intersections with \([u_3,z],[u_3,y]\). Central projection from \(u_2\) along \([y,u_4]\) gives \(b_y<b_x<u_4\); from \(u_3\) along \([u_1,y]\) it gives \(u_1<c_z<c_y\). All four intersections lie within \(L\) by convexity. Also \(b_y<c_y\): the rays through \(u_2,u_3\) from \(y\) occur in that order as seen on \(L\), because \(y\) is strictly on the interior side of the supporting line \(u_2u_3\). Explicitly choose coordinates with \(u_1=(0,0), u_4=(1,0)\), \(u_2,u_3\) above and \(y\) below the horizontal line. The determinant of the two ray vectors has the sign of the clockwise triangle \((y,u_2,u_3)\), and the ray vectors are positive multiples of \(b_y-y,c_y-y\); this gives the claimed order, strictly.

Now \([u_1,u_2,x]\) contains \([u_1,u_2,b_y]\), \([u_2,u_3,y]\) contains the quadrilateral \(u_2,u_3,c_y,b_y\), and \([u_3,u_4,z]\) contains \([u_3,u_4,c_y]\). The three smaller pieces partition the half quadrilateral. Their shared open segments \(u_2b_y\) and \(u_3c_y\) are in the strict interiors of the first and third larger triangles, respectively: \(b_y\) is strictly between \(u_1\) and \(b_x\), and \(c_y\) is strictly between \(c_z\) and \(u_4\), each on a transverse line through the relevant triangle. On the cut \(L\), the strict interior intervals from the larger triangles are \((u_1,b_x),(b_y,c_y),(c_z,u_4)\), which together cover \((u_1,u_4)\). The boundary edges of the hexagon are irrelevant. Relabeling cyclically by three positions proves the same for the other half. This proves the strict covering lemma, including hexagons with concurrent long diagonals or parallel sides.

## 2. A positive slack lift into the fixed polytope

Translate the target hexagon to contain \(0\) in its interior and write it as the six irredundant side inequalities \(1-u_i\cdot w\ge0\). Then the cyclically labeled \(u_i\) are the six extreme points of its polar, with \(0\) in its interior. By the lemma, after cyclic relabeling
\[
 0=\alpha u_1+\beta u_2+\eta q,\quad
 \alpha,\beta,\eta>0,\quad \alpha+\beta+\eta=1,\quad
 q=(u_3u_5)\cap(u_4u_6).
\]
Write \(q\) as a strict convex combination of \(u_3,u_5\) and separately of \(u_4,u_6\). Define \(\lambda_1=\alpha,\lambda_2=\beta\), and split \(\eta/2\) along each of the two diagonals using these two coefficient pairs. All \(\lambda_i>0\), and with \(\chi=(0,0,1,-1,1,-1)\),
\[
 \sum_i\lambda_i=1,\qquad \sum_i\lambda_i u_i=0,\qquad
 \sum_i\chi_i\lambda_i=0,\qquad \sum_i\chi_i\lambda_i u_i=0 .
\]
Consequently \(w\mapsto(\lambda_i(1-u_i\cdot w))_{i=1}^6\) lands in the fixed affine hull equations of \(P\), and its nonnegativity constraints are exactly those of the target hexagon. Its linear part is injective because the polar normals span the plane and every weight is positive. The image of \(0\) has all coordinates positive, so the plane section is proper. The ambient polytope has dimension four, since the two displayed affine equations are independent and admit a strictly positive solution. At \(z_3+z_5=z_4+z_6=0\) it has the segment on the first two coordinates; at the same sums equal to \(1/2\) it has the product of two independent segments, a square. At intermediate values the first coordinates and each pair of remaining coordinates are scaled sections of these faces with complementary factors. Thus it is precisely their join and is compact. The lower bound completes the proof.
