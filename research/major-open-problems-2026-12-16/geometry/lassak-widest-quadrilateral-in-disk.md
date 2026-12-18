# The widest quadrilateral in a disk

Research proof, December 2026. Let \(w(K)=\min_{|u|=1}(h_K(u)+h_K(-u))\). [Lassak, *Approximation of convex bodies by polytopes with respect to minimal width and diameter*, Colloq. Math. 149 (2017), pp. 23–24](https://www.impan.pl/shop/en/publication/transaction/download/product/92128#page=3) conjectures that the kite he exhibits maximizes \(w(Q)\) over quadrangles inscribed in the disk of width \(1\). The printed expression \(8\sqrt3/9\) is a factor-two typo at that normalization: the adjacent decimal \(0.7698\) and the listed coordinates instead give \(4\sqrt3/9\). We prove the upper bound with this corrected normalization. Gritzmann–Lassak already proved that the disk is worst among centrally symmetric planar bodies ([1989, main theorem (3), proof p. 633](https://link.springer.com/content/pdf/10.1007/BF02187752.pdf#page=7)); the new quadrilateral upper bound thus determines \(\Lambda_4(\mathcal M^2)=4/(3\sqrt3)\). It does not address non-symmetric bodies or even numbers of vertices larger than four.

**Theorem.** Every convex polygon \(Q\) with at most four vertices contained in a radius-\(R\) disk satisfies
\[
                        w(Q)\ \le\ \frac{8R}{3\sqrt3},
\]
and equality is attained by Lassak's kite.

**Proof.** It suffices to consider cyclic quadrilaterals. Indeed, for a full-dimensional \(Q\), push its vertices along rays from an interior point \(o\) to the boundary circle. Because the vertex rays do not lie in a closed half-plane through \(o\), their boundary endpoints surround \(o\) too. Thus the resulting hull contains all old vertices. When there are only three, add a fourth point on the circle. A segment or point has zero width.

Write \(A,B,C,D\) for the cyclic order, counterclockwise. For each directed edge, pick the farther of the other two vertices; its distance to the edge-line is the width perpendicular to it. Write \(e= B-A\) and \(f=D-C\). The difference between the distances of \(C,D\) from \(AB\) is \(-\det(e,f)/|e|\), whereas the difference between the distances of \(A,B\) from \(CD\) is \(+\det(e,f)/|f|\). Thus for the opposite edges \(AB,CD\) we can choose the farther vertices to be respectively either \(C,B\), or \(D,A\), even at a tie. For the opposite edges \(BC,DA\) the choices are respectively either \(D,C\), or \(A,B\).

There is accordingly an apex whose two incident edges have their chosen farther vertices among its two neighbors. For the choices at \(AB,BC\), the four pairs \((C,A),(D,A),(C,D),(D,D)\) give the apex \(B,A,C,D\) respectively. On the triangle consisting of this apex and its neighbors let \(\alpha\) be the apex angle and \(\beta,\gamma\) the two other angles. The widths at the two incident edges are the corresponding triangle altitudes. By the sine rule,
\[
\begin{aligned}
 w(Q)
 &\le 2R\sin\alpha \min(\sin\beta,\sin\gamma)
 \le 2R\sin\alpha\cos(\alpha/2)\\
 &=4R\,s(1-s^2)\ \le\ \frac{8R}{3\sqrt3},
 \qquad s=\sin(\alpha/2).
\end{aligned}
\]
The middle inequality follows by using the smaller of \(\beta,\gamma\), which is at most \((\pi-\alpha)/2<\pi/2\). The last maximum occurs at \(s=1/\sqrt3\).

For equality take the four points
\[
 R(1,0),\quad R(-1/3,2\sqrt2/3),\quad R(-1,0),\quad
 R(-1/3,-2\sqrt2/3).
\]
At each of the two edges incident to \(R(1,0)\), the opposite reflected flank vertex gives width \(8R/(3\sqrt3)\); the left vertex is only \(2R/\sqrt3\) away. At each of the other two edges \(R(1,0)\) is at distance \(2\sqrt{2/3}\,R>8R/(3\sqrt3)\). A polygon's minimum width occurs at an edge normal: on an open angular chamber where both support vertices are fixed, the positive width satisfies \(w''=-w\) and so cannot have a minimum there. Thus the displayed kite attains the bound.

The cyclic equality cases also have a simple description. Put \(R=1\) and \(\theta_0=\arccos(-1/3)\). The apex equality forces the apex and its flank vertices, up to rotation, to be at angles \(0,\theta_0,2\pi-\theta_0\); the fourth angle \(\theta\) lies strictly between the flanks. The two apex sides have width equal to the altitude to the other flank exactly when
\[
                  2\pi-2\theta_0\ \le\ \theta\ \le\ 2\theta_0.
\]
For example, the outward normal at the edge from angle \(0\) to \(\theta_0\) is at \(\theta_0/2\), and the farther flank condition is \(\cos(\theta-\theta_0/2)\ge\cos(3\theta_0/2)\), equivalent to \(\theta\le2\theta_0\) for a strictly intervening \(\theta\); reflect for the other side. On this interval the distance of the apex to the edge from \(\theta_0\) to \(\theta\) is \(2\sin(\theta_0/2)\sin(\theta/2)\ge 8/(3\sqrt3)\), and similarly for the other edge. This recovers the fourth-vertex variation described by Lassak and classifies the cyclic optimizers. \(\square\)

Priority check: the original paper provides the example and the conjecture, not the upper bound. A targeted search by the exact title/constant, by widest quadrangle in a disk, and by the Gritzmann–Lassak approximation functional found no exact upper bound in a later primary source.