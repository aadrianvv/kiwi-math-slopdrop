# The sharp thin-body separation of incenter and circumcenter

[Croft–Falconer–Guy, *Unsolved Problems in Geometry*, A25, p. 36 (1991)](https://link.springer.com/book/10.1007/978-1-4612-0963-8) asks how far various centers of a convex body can lie apart under diameter, radius, width, and (in the plane) perimeter or area normalization. We consider the incenter and the circumcenter, and obtain the first-order sharp joint diameter–inradius law in every fixed dimension. This is one pair in A25, not a classification for the other centers.

Let \(n\ge2\), \(C=\sqrt{(n-1)/(2n)}\), and let \(S_n(r)\) be the supremum of \(|I-O|\) over all diameter-one convex bodies of inradius \(r\) in \(\mathbb R^n\), where \(O\) is the center of the smallest enclosing ball and \(I\) is any center of an inscribed ball of maximal radius. Then
\[
 \boxed{\displaystyle
 S_n(r)= C-\left(1+\frac{2C-1}{n}\right)r+O_n(r^2)
 \quad\text{as }r\downarrow0.}                                  \tag{1}
\]
In particular, \(C\) is the sharp supremum of the center separation divided by diameter.

## 1. The scalar baseline and a thin slab

Write \(R\) for the circumradius and \(s=|I-O|\). The inball contained in the circumball gives \(s+r\le R\). For arbitrary diameter \(D\), [Henk, *A generalization of Jung's theorem* (1992), proof of Lemma 3, equation (2.2)](https://page.math.tu-berlin.de/~henk/preprints/henk%26a%20generalization%20of%20jung%27s%20theorem.pdf#page=3) and Jung's inequality in dimension \(n-1\) imply
\[
 R^2\le C^2D^2+r^2.
\]
Indeed the circumball is supported by a simplex of contact points containing \(O\) in its relative interior. If this simplex has dimension below \(n\), use the lower-dimensional Jung bound; otherwise (2.2) bounds \(R^2\) by the largest squared \((n-1)\)-section circumradius of that simplex plus its squared inradius about \(O\). The latter is at most \(r^2\). Equivalently the closest facet of the contact simplex has the perpendicular foot of \(O\) inside it, and its own circumradius and its distance from \(O\) give the Pythagorean estimate. Thus \(s\le\sqrt{C^2D^2+r^2}-r<CD\). This is a short consequence of prior inequalities; it does not give the linear coefficient in (1) except when \(n=2\).

Normalize \(D=1\) and \(O=0\) henceforth. A centered ball at \(I\) is a maximal inball exactly when its contact support normals have the origin in their convex hull (for the needed necessity, otherwise strict separation and compactness allow a small shift increasing the minimum support gap). Choose at most \(n+1\) of these normals with positive balancing weights \(\tau_i\) of sum one. Some \(\tau_i\ge1/(n+1)\). For every \(z\in K\), each contact inequality gives \(u_j\cdot(z-I)\le r\); their balance also gives \(u_i\cdot(z-I)\ge-(1-\tau_i)r/\tau_i\). So \(K\) lies in a slab of thickness at most \((n+1)r\). Since the circumcenter is in \(K\), the slab direction gives a hyperplane \(E\) through \(0\) such that every point of \(K\) is within \((n+1)r\) of \(E\).

## 2. The first-order upper bound

We may suppose \(s\ge C-2r\), since smaller separations already satisfy the upper bound in (1). In particular \(R=C+O_n(r)\). The outer contact points, of norm \(R\), have \(0\) in their convex hull. Project onto \(E\) and use Carathéodory to get at most \(n\) projected contact points \(v_i\) with strictly positive balancing weights \(\lambda_i\). For all these points, \(|v_i|^2=R^2+O_n(r^2)\), and their pair distances are at most one. The variance identity gives
\[
 2\sum_i\lambda_i |v_i|^2=\sum_{i,j}\lambda_i\lambda_j|v_i-v_j|^2
 \le1-\sum_i\lambda_i^2 .
\]
Since \(2R^2=1-1/n+O_n(r)\), there must be \(n\) points for small \(r\); index them by \(0,\ldots,n-1\). Also \(v_i\cdot v_j\ge R^2-1/2-O_n(r^2)\) for \(i\ne j\). Dotting the balance with \(v_i\) gives \(\lambda_i\le1-2R^2+O_n(r^2)=1/n+O_n(r)\); the sum yields the same error on both sides. In the variance identity the total weighted deficit from the unit pair distances is \(O_n(r)\). The weights are bounded away from zero, hence every pair distance squared is \(1+O_n(r)\). Consequently these projected points are a regular, centered, edge-one \((n-1)\)-simplex up to \(O_n(r)\) in vertex positions, after a common orthogonal change of coordinates. To check this last step directly, match any \(n-1\) of the vertices to the corresponding regular-simplex basis: the two Gram matrices differ by \(O_n(r)\), so polar decomposition gives an orthogonal matching up to \(O_n(r)\); the balancing relation gives it for the last vertex.

Let \(x=P_EI\). Then \(|x|^2=s^2+O_n(r^2)\). Since the full inball at \(I\) and each preimage contact point are contained in a diameter-one body, \(|x-v_i|\le 1-r\) for each \(i\). These inequalities give \(x\cdot v_i\ge-1/(2n)-O_n(r)\). For the matched exact regular vertices \(w_i\), the halfspaces \(y\cdot w_i\ge-1/(2n)\) describe their simplex; consequently \(x\) lies in that simplex dilated by \(1+O_n(r)\) about \(0\). Its norm is at least \(C-O_n(r)\). If \(\mu_i\) are the corresponding barycentric coordinates after undilating, then
\[
 \left|\sum_i\mu_i w_i\right|^2=C^2-\tfrac12(1-\sum_i\mu_i^2).
\]
So some \(\mu_i\ge\sum_i\mu_i^2=1-O_n(r)\), hence one projected contact vertex \(v_0\), relabeled, is within \(O_n(r)\) of \(x\).

Set \(R=C-\alpha r,\ s=C-\beta r,\ \lambda_0=1/n+\gamma r\); these three coefficients are bounded under the bounds just proved. The inball constraint gives \(\beta\ge\alpha+1\). Two sharper comparisons depend on \(\lambda=\lambda_0\). First consider the variance of the \(n-1\) anchors other than \(v_0\); their weighted sum is \(-\lambda v_0\). Their total pair variance is at most \((n-2)(1-\lambda)^2/(2(n-1))\) by the unit distance bound and Cauchy–Schwarz on their weights. Therefore
\[
 R^2(1-2\lambda)
 =(1-\lambda)\sum_{i>0}\lambda_i|v_i|^2-\lambda^2|v_0|^2+O_n(r^2)
 \le \frac{n-2}{2(n-1)}(1-\lambda)^2+O_n(r^2).                     \tag{2}
\]
Second, since \(|x-v_0|=O_n(r)\), the squared-distance sum of the other anchors around \(x\) satisfies
\[
 R^2+s^2+O_n(r^2)
 =\sum_{i>0}\lambda_i|x-v_i|^2
 \le (1-\lambda)(1-r)^2.                                         \tag{3}
\]
In (3) the full sum follows from \(\sum\lambda_i v_i=0\), and the removed term has size \(O_n(r^2)\). Expanding (2) gives \(\gamma\ge-2C(n-2)\alpha-O_n(r)\), and (3) gives \(\gamma\le2C(\alpha+\beta)-4C^2+O_n(r)\). Hence \(\beta\ge 2C-(n-1)\alpha-O_n(r)\). Taking weights \((n-1)/n\) and \(1/n\) on this inequality's companion \(\beta\ge1+\alpha\) and on this inequality, respectively, eliminates \(\alpha\) and gives
\[
 \beta\ge1+(2C-1)/n-O_n(r).
\]
This proves the upper bound in (1), uniformly in the body and in the choice of largest inball.

## 3. Extremizing construction to first order

In a fixed \((n-1)\)-plane \(E\), take a regular \((n-2)\)-simplex of unit edge length with centered vertices \(q_i\) in \(E\cap e_1^\perp\), of circumradius \(b=\sqrt{(n-2)/(2(n-1))}\). For \(n=2\) interpret this as the single point \(q_1=0\). Let \(h=\sqrt{R^2-b^2}\). The base vertices are \(v_i=-he_1+q_i\), and the apex is \(v_0=Re_1\). Their circumball has center \(0\) and radius \(R\), since all have norm \(R\) and their convex hull contains \(0\). Form the convex hull of these points and the ball of radius \(r\) centered at \(I=(R-r)e_1\). The latter ball is contained in the circumball, so the outer center and radius are unchanged. The body's thickness perpendicular to \(E\) is exactly \(2r\), attained at the unique top and bottom points of that ball; thus its inradius is \(r\), with unique incenter \(I\).

Choose \(R\) so that the distance from each base vertex to the farthest point of the inball is exactly one:
\[
 r+\sqrt{(R-r+h)^2+b^2}=1.
\]
Equivalently put \(A(r)=r+\sqrt{(1-r)^2-b^2}\) and \(R=(A+b^2/A)/2\), with \(h=(A-b^2/A)/2\). At \(r=0\), \(R=C\), \(A=1/(2C)\), and \(R'(0)=(1-2C)/n\). Thus \(R\le C\) for small \(r\), strictly so for \(n\ge3\). Base–base distances are one when there is more than one base vertex, and the apex–base distance squared is \(2R(R+h)\le1\) (it is increasing in \(R\), with equality at \(C\)). Inball–apex and inball–inball distances are at most \(2r<1\). The whole convex hull therefore has diameter one, realized by a base/inball pair even in \(n=2\). Its separation is \(R-r=C-[1+(2C-1)/n]r+O_n(r^2)\), completing (1).

As separate scalar consequences for this pair, the supremum of separation divided by circumradius is \(1\), and in the plane that of separation divided by perimeter is \(1/4\): the upper bounds follow from containment and from perimeter at least twice the diameter, and the thin planar construction tends to a diameter-one segment. Ratios to inradius, minimum width, or in the plane the square root of area are unbounded by the same thin construction. None of these observations claims anything for centroid or boundary-centroid pairs.

**Prior scope.** The diameter-order upper bound by itself is an application of Henk and Jung. The [2025 Brandenberg–González Merino–Runge complete \((r,D,R)\) diagram in dimension three](https://arxiv.org/abs/2509.05028) concerns the radii, not relative positions of their centers. The [Nazarov–Ryabogin–Yaskin centroid/boundary-centroid theorem](https://arxiv.org/abs/2305.15646) and its [November 2026 higher-dimensional extension](https://arxiv.org/abs/2611.11635) concern a different pair. Targeted searches did not locate the first-order joint diameter–inradius law above. No formula for arbitrary positive \(r\) away from the thin limit is claimed.
