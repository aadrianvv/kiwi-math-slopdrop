# Exact area optimizer for one-gap planar reduced bodies

**Theorem.** Among planar reduced convex bodies of minimum Euclidean width \(1\) whose directions of width \(>1\) form a single nonempty interval modulo \(\pi\), the largest area is attained, uniquely up to Euclidean isometry, by the body specified below. With
\[
 m_*=\arcsin\sqrt{\frac{1+\sqrt{17}}8},\qquad
 t_*=\arcsin(2\sin m_*-\csc m_*),
\]
the exact area is
\[
 m_*-\frac{t_*}{2}+\cos m_*\sin t_*-\frac12\sin t_*\cos t_*
               =0.7945785086\ldots .
\]
Moreover the quarter-disk of radius \(1\) is not a local area maximum among reduced bodies of width \(1\): there are larger-area bodies arbitrarily close to it.

**Scope and priority.** [Lassak (1990), width-gap structure, restated as Theorem 5 in Lassak–Martini (2011)](https://www.sciencedirect.com/science/article/pii/S0723086911000077) supplies the two straight arms of a width gap. [Kominers (2026), §§2–5](https://arxiv.org/html/2606.28612) uses a particular center-curve ansatz with one such gap to refute Lassak’s global \(\pi/4\) conjecture, obtaining area \(0.786215\ldots\). His [§7](https://arxiv.org/html/2606.28612#S7) asks about local extremality of the quarter-disk and the disk. Here we optimize over **all** one-gap bodies, including nonsmooth and zero-curvature configurations, not just his two-parameter ansatz. The [disk local solution](kominers-reduced-planar-bodies-disk-not-local-area-maximum.md) is a separate companion. Targeted searches found no exact one-gap optimizer; the unrestricted maximum over arbitrary reduced bodies remains open.

## 1. Complete, nonsmooth one-gap parametrization

Rotate so the closed width-one interval is \([0,2m]\) on the normal projective circle; the gap is \((2m,\pi)\) and \(\pi/4\le m<\pi/2\) by Lassak’s gap-angle bound. Put \(u_\theta=(\cos\theta,\sin\theta)\) and \(v_\theta=u_\theta'\). On \((0,2m)\), for a support function \(h\) the relation \(h(\theta)+h(\theta+\pi)=1\) means its two nonnegative support-curvature measures sum to \(d\theta\). Thus they have densities in \([0,1]\), there are no interior atoms, and \(h,h'\) have finite one-sided limits at the ends. The support contacts \(a(\theta),b(\theta)\) in opposite directions satisfy \(a-b=u_\theta\); their midpoint \(c\) obeys \(c'(\theta)=r(\theta-m)v_\theta\) almost everywhere, where \(r\) is half the signed difference of their curvature radii and \(-1/2\le r\le1/2\). Translate so \(c(0)=0\), giving
\[
 a(\theta)=c(\theta)+\tfrac12u_\theta,\quad b(\theta)=c(\theta)-\tfrac12u_\theta,\qquad
 c(\theta)=\int_0^\theta r(s-m)v_s\,ds .
\]

Lassak’s gap description pairs the boundary segments \(a(2m)b(0)\) and \(b(2m)a(0)\), one perpendicular to \(u_{2m}\) and the other to \(u_\pi\). Interchanging the active interval with its antipodal copy if necessary, the first is perpendicular to \(u_\pi\). The contacts in the open gap are then \(a(2m)\) and \(a(0)\) in the two opposite directions: each is supported at both bounding normal directions of its cone, and hence is the unique contact in their open intervening interval. Since \(a(0)=(1/2,0)\), equality of the width to one at both ends forces
\[
        a(2m)=(-1/2,\cot m).
\]
Indeed the width in the gap is \((a(2m)-a(0))\cdot u_\theta\); its values at \(\pi,2m\) give the two coordinates. This endpoint relation is exactly the same endpoint integral as for constant \(r=\tfrac12\cot^2m\), since that constant yields \(c(2m)=\tfrac12\cot^2m(u_{2m}-u_0)\). Equating the two components of the integral in the frame rotated by \(m\) therefore gives
\[
  \int_{-m}^m r(x)\cos x\,dx=\cot^2m\sin m,\qquad
  \int_{-m}^m r(x)\sin x\,dx=0.                                          \tag{1}
\]

Conversely take any measurable \(r\in[-1/2,1/2]\) on \([-m,m]\) satisfying (1). Use the support value of \(a(\theta)\) on \([0,2m]\), that of the fixed point \(a(2m)\) on \([2m,\pi]\), that of \(b(\theta-\pi)\) on \([\pi,\pi+2m]\), and that of the fixed point \(a(0)\) on \([\pi+2m,2\pi]\). The endpoint equality gives continuity. The support-curvature densities on the two active intervals are \(1/2+r\) and \(1/2-r\); they are zero in the gaps. The two edges are positive atoms of mass \(\cot m\), at \(\pi\) and \(\pi+2m\); the other derivatives match. At \(\pi\) the contact jump is \(b(0)-a(2m)=(0,-\cot m)\). At \(\pi+2m\) it is \(a(0)-b(2m)=\cot m\,v_{\pi+2m}\), by the same endpoint equality. This proves convexity. The width is one on the active interval and, in the gap, \(\cos z+\cot m\sin z>1\) for \(z=\pi-\theta\in(0,\pi-2m)\), using \(\cot m=\tan((\pi-2m)/2)\). Both active support functions are continuously differentiable in the interiors, including where a curvature density vanishes, so their faces are singletons. Any width-one subbody must retain all these contacts by adding the two support inequalities. Their limits include the gap vertices, giving every support value, hence the whole body. Thus each feasible \(r\) represents a reduced body even when one active curve is locally a point.

## 2. A strictly concave optimization with two moments

The boundary area integral, or the formula in [Kominers §4](https://arxiv.org/html/2606.28612#S4) applied to the absolutely continuous arcs above, gives
\[
 A(r)=\frac m2+\frac14\sin 2m+Q(r),\qquad
 Q(r)=\frac12\int_{-m}^m\int_{-m}^m r(x)r(y)\sin|x-y|\,dx\,dy.            \tag{2}
\]
Indeed the two arcs contribute \(2r\,c\cdot u_\theta+1/2\) to the oriented boundary integrand, and the two edges have total cross-product contribution \(\tfrac12\sin 2m\).

If \(f\) has zero moments against both \(\cos x,\sin x\), its potential \(P_f(x)=\int_{-m}^m f(y)\sin|x-y|\,dy\) satisfies \(P_f''+P_f=2f\) and \(P_f(\pm m)=0\) by the moment constraints. Consequently
\[
 Q(f)=\tfrac14\int_{-m}^m(P_f^2-P_f'^2)<0
\]
for nonzero \(f\), by the Dirichlet Poincaré inequality on this interval of length \(2m<\pi\). Thus \(Q\) is strictly concave on the fixed-moment fibre.

Define \(t\in[0,m)\) by \(\sin t=2\sin m-\csc m\). The unique optimizer is
\[
                          r_*(x)=\tfrac12\mathbf 1_{\{|x|\ge t\}} .
\]
It satisfies (1) since \(\int r_*\cos=\sin m-\sin t\), and it is even. For \(|x|\le t\), \(P_{r_*}(x)=(\cos t-\cos m)\cos x\). Subtract this cosine term from the potential. The difference is zero centrally, and on \(t<|x|\le m\) equals \(1-\cos(|x|-t)\ge0\), by the differential equation and zero value/derivative at the join. Where the difference is positive the optimizer is at the upper constraint \(r_*=1/2\). Thus for any admissible \(r\), \(\int P_{r_*}(r-r_*)\le0\) by (1), and strict negative \(Q(r-r_*)\) for any distinct choice proves uniqueness. At \(m=\pi/4\), \(t=0\) and the same computation applies (or the cosine moment already forces the constant \(1/2\)).

## 3. Exact scalar maximum and the quarter-disk endpoint

The within-side integrals of \(Q(r_*)\) sum to \(\tfrac12[(m-t)-\sin(m-t)]\), and the cross integral is \(\tfrac12(\cos t-\cos m)(\sin m-\sin t)\). Substituting in (2) simplifies to
\[
                         A_*(m)=m-\tfrac12t+\cos m\sin t-\tfrac12\sin t\cos t.
\]
Write \(z=\csc^2m\), which decreases from \(2\) to \(1\). Differentiating \(\sin t=2\sin m-\csc m\) and using \(\cos t=\cos m\,\sqrt{4-z}\) gives
\[
      A_*'(m)=\cos^2m\,[4+z-(2+z)\sqrt{4-z}].
\]
The sign of the bracket is the sign of \(z(z^2+z-4)\), by subtracting the squares of its positive terms. Thus there is exactly one maximum, at \(\sin^2m=(1+\sqrt{17})/8\), giving the stated value and uniqueness.

At \(m=\pi/4\), \(r_*\equiv1/2\), so \(a(\theta)=u_\theta-u_0/2\) is a quarter-circle and \(b(\theta)=-u_0/2\) is its center: this is the quarter-disk. The right area derivative there is \(3-2\sqrt2>0\). As \(m\downarrow\pi/4\), \(t\downarrow0\) and the contact-curve integrals and support functions converge uniformly to the quarter-disk’s (the difference of the densities on the common active interval tends to zero in \(L^1\)). This gives the strictly larger reduced bodies arbitrarily close to the quarter-disk.
