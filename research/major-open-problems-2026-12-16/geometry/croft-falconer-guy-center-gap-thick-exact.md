# The exact incenter–circumcenter gap near the ball endpoint

This is a companion to the [thin-body first-order law](croft-falconer-guy-incenter-circumcenter-thin-sharp.md) for the same pair in Croft–Falconer–Guy A25; it concerns the opposite endpoint. For a diameter-one convex body of inradius \(r\), let \(s\) denote the distance between an arbitrary incenter and the circumcenter, and let \(S_n(r)\) be its supremum in dimension \(n\). Write \(C_n=\sqrt{(n-1)/(2n)}\).

**Exact result.** If \(n\ge3\) and \(2/5\le r\le1/2\), then
\[
 S_n(r)=\frac{\sqrt{2(1-r)^2-r^2}-r}{2}.                          \tag{1}
\]
If \(n=2\) and \(9/20\le r<1/2\), then \(S_2(r)\) is the unique positive root \(s\) of
\[
 r+\sqrt{(r+s)^2+s^2+2s\sqrt{(r+s)^2-1/4}}=1,\qquad r+s>1/2.    \tag{2}
\]
In both cases the supremum is attained; at \(r=1/2\) it is zero. Writing \(\delta=1-2r\), the planar formula gives \(S_2(r)=\delta-\sqrt2\,\delta^{3/2}+O(\delta^2)\), whereas (1) gives \(S_n(r)=\delta-\delta^2+O(\delta^3)\) for \(n\ge3\). The two endpoint results leave an intermediate-\(r\) gap.

### Common upper bound

Put the circumcenter at zero, the incenter at \(s e_n\), and set \(\rho=r+s\). If \(s=0\) the desired bound is trivial; otherwise these coordinates are available by rotation. The circumball has radius \(R\ge\rho\). Choose balanced contact points (their convex hull contains zero) on its sphere and shrink them by \(\rho/R\). They remain in the body by convexity, still balance about zero, and their convex hull \(P\) now has circumradius \(\rho\) and diameter at most one. If \(\rho>C_n\), the contact simplex supporting its circumball must be full dimensional by Jung's theorem. Its centered inradius is at least \(\sqrt{\rho^2-C_n^2}\) by the nearest-facet estimate [Henk 1992, (2.2)](https://page.math.tu-berlin.de/~henk/preprints/henk%26a%20generalization%20of%20jung%27s%20theorem.pdf#page=3) and Jung in dimension \(n-1\). Indeed the nearest facet contains the perpendicular foot, with its circumscribed radius bounded by \(C_n\). Thus some scaled contact point has axial coordinate at most \(-\sqrt{\rho^2-C_n^2}\). If \(\rho\le C_n\), balance alone gives a contact with nonpositive axial coordinate. The distance from that point to the farthest point of the inball yields the general bound
\[
 r+\sqrt{\rho^2+s^2+2s\sqrt{(\rho^2-C_n^2)_+}}\le1.               \tag{3}
\]
The left side is strictly increasing in \(s\ge0\) for fixed \(r>0\).

### Sharpness in dimension at least three

Let \(s\) be the value in (1) and \(\rho=r+s\). Then \(r+\sqrt{\rho^2+s^2}=1\). In the indicated interval, \(\rho\) decreases with \(r\) and
\[
 \rho\le(2+\sqrt{14})/10<1/\sqrt3\le C_n .
\]
Also \(s\le1-2r<r\). Take a regular \((n-1)\)-simplex of radius \(\rho\) in the hyperplane \(x_n=0\), centered at zero, and take its convex hull with the radius-\(r\) ball centered at \(s e_n\). The simplex vertices balance and lie at radius \(\rho\); the ball is contained in the radius-\(\rho\) ball about zero. Hence the circumball has radius \(\rho\) and center zero. The vertical slab between \(s-r\) and \(s+r\) has width \(2r\) and contains the hull, so the inscribed ball is maximal. The simplex diameter is \(\rho/C_n\le1\), the inball diameter is \(2r\le1\), and every simplex vertex is at distance exactly \(r+\sqrt{\rho^2+s^2}=1\) from its farthest point in the inball. Taking a convex hull does not increase the diameter, so the body has diameter one and attains (3).

### Sharpness in the plane

For \(r<1/2\) the left side of (3) is below one at \(s=1/2-r\), and strictly above one at \(s=1-2r\). Thus its root uniquely solves (2) in that interval. Set \(h=\sqrt{\rho^2-1/4}\) and take the three contact points
\[
 (1/2,-h),\qquad(-1/2,-h),\qquad(0,\rho).
\]
They lie on the centered radius-\(\rho\) circle and balance about the origin. Since \(r\ge9/20\) and \(s<1-2r\), we have \(\rho\le 11/20<1/\sqrt3\) and \(h\le\sqrt{(11/20)^2-1/4}<7/20\le r-s\). Their convex hull with the radius-\(r\) ball at \((0,s)\) therefore has the desired circumball and lies in the vertical width-\(2r\) slab from \(s-r\) to \(s+r\), proving maximality of the inball. The base is a diameter-one chord. Each pole-to-base distance is at most one because \(\rho+h\le\sqrt3/2\) for \(\rho\le1/\sqrt3\). Each base vertex to its farthest inball point gives exactly one by (2); the pole-to-inball maximum and the inball diameter are both \(2r\le1\). This proves equality.

For the stated expansion put \(a=\delta-s\). Then \(\rho=\tfrac12+\delta/2-a\) and \(0\le h=O(\sqrt\delta)\). Equation (2) first gives \(a=O(\delta^{3/2})\) by subtraction of \(r+\rho=1-a\); hence \(h=\sqrt{\delta/2}+O(\delta)\). Re-expanding the square root in (2) gives \(a=2\delta\sqrt{\delta/2}+O(\delta^2)\), as claimed. Expansion of (1) is immediate. For both constructions, at the common endpoint \(r=1/2\) the body is a radius-\(1/2\) ball.
