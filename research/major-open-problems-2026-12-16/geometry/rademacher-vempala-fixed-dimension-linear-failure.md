# Fixed-dimensional failure of the random-plane linear convexity bound

Companion to the [high-dimensional analytic counterexample](rademacher-vempala-random-plane-convexity-counterexample.md), 18 December 2026. Proof checked independently internally; not externally refereed. The distribution and relative symmetric-difference distance are those in [Rademacher–Vempala, §5, printed p.480](https://www.math.ucdavis.edu/~lrademac/convex.pdf#page=12).

**Theorem.** For every fixed \(n\ge5\) and all small \(s>0\) there is an origin-symmetric compact starbody \(S_s\subset\mathbb R^n\) whose relative distance from every convex set is at least \(c_n s\), while its sampled central two-plane fails convexity with probability at most \(C_n s^{(n-2)/2}\). Thus even allowing a separate arbitrary finite multiplicative constant in each fixed dimension \(n\ge5\) cannot give the conjectured linear dependence on the plane failure rate. All constants here may depend on \(n\); the exponential, dimension-uniform construction is separate. The present examples are Lipschitz radial, not claimed analytic.

## 1. A shallow waist costs linear volume

In axial coordinates \((z,y)\in\mathbb R\times\mathbb R^{n-1}\) put
\[
 S_s=\{(z,y):|z|\le1,\ |y|\le R_s(z)\},
 \qquad R_s(z)=\frac{1+\sqrt{1+4s z^2}}2 .
\]
It lies between the Euclidean unit ball and the Euclidean ball of radius two for small \(s\). Its positive degree-one gauge is described below, giving the starbody property. For fixed \(n\), uniformly on \([-1,1]\),
\[
 |(S_s)_z|_{n-1}=V_0\big(1+(n-1)s z^2+O_n(s^2)\big),\qquad
 V_0=|B_2^{n-1}|.
\]
So on each \(I_+=[3/4,1]\) and \(I_-=[-1,-3/4]\) the slice volume is at least \(V_0[1+(n-1)s/2]\) for small \(s\), while on \(J=[-1/4,1/4]\) it is at most \(V_0[1+(n-1)s/8]\).

If a compact convex \(D\) satisfied \(|D\triangle S_s|< V_0(n-1)s/32\), the mean of its slice volumes on each \(I_\pm\) would exceed \(V_0[1+3(n-1)s/8]\) (divide the allowed loss by interval length \(1/4\)). Pick a slice in each interval exceeding this bound. The Brunn–Minkowski inequality implies that every slice between them, hence every slice in \(J\), reaches the same bound. The excess of \(D\) over \(S_s\) there is at least \(V_0(n-1)s/8\), a contradiction. This argument does not presume rotational symmetry of \(D\). The volume of \(S_s\) stays between positive fixed bounds, proving the relative lower estimate (and the empty or lower-dimensional competitor is no better). An unbounded full-dimensional convex competitor has infinite volume; any bounded full-dimensional convex competitor has null boundary and may be replaced by its compact closure.

## 2. The thin exceptional set of planes

Away from the axis the gauge is
\[
 g_s(z,y)=\max\{|z|,\ |y|-s z^2/|y|\},
\]
extended by \(g_s(z,0)=|z|\). Indeed its unit sublevel set is exactly \(S_s\), by solving the quadratic in \(|y|\); this formula is positive and degree-one homogeneous. It is continuous and even, Lipschitz on the sphere as is also seen from the cutoff representation below.

If \(t=z/|(z,y)|\) on the unit sphere, the second term is active only where \(|t|\le1/\sqrt 2\): outside that region \(\sqrt{1-t^2}\le |t|\) already. Choose a smooth even cutoff \(0\le\chi\le1\), equal to one on \(|t|\le 1/\sqrt2\) and zero for \(|t|\ge9/10\). Then the gauge on the sphere is exactly the maximum of \(|t|\) and
\[
 f_s(t)=\sqrt{1-t^2}-s\chi(t)t^2/\sqrt{1-t^2}.
\]
Indeed the modified second term remains no larger than \(\sqrt{1-t^2}\) wherever the cutoff could change it, and thus still inactive there. Its perturbation is smooth everywhere in \(t\) including near the poles, with fixed bounded first two derivatives after division by \(s\).

For a two-plane \(E\), put \(a=|P_E e_1|\), and let \(t=t(\theta)\) on its unit circle. If \(a<1\), the radius-of-curvature expression (value plus second angular derivative) of \(\sqrt{1-t^2}\) is
\[
 \frac{1-a^2}{(1-t^2)^{3/2}}\ge1-a^2 ,
\]
using \(t''=-t\) and \(t^2+(t')^2=a^2\). Since \(|t|,|t'|,|t''|\le1\), the perturbation changes this expression by at most \(Cs\), with \(C\) absolute. For \(1-a^2\ge Cs\), the positively homogeneous extension of the second term is convex on \(E\): it is even, positive off zero on this plane for sufficiently small \(s\), and its tangent Hessian away from zero is nonnegative. The absolute axial linear function is convex, so their maximum is convex, and the section is convex as claimed.

The direction of each uniform point of \(S_s\) has density \(\rho^n/\mathbb E\rho^n\) against uniform sphere probability, with \(1\le\rho\le2\). The pair density is therefore bounded by \(4^n\), uniformly in \(s\). For a pair of independent uniform directions their span is Haar on the Grassmannian and \(a^2\) has the \(\mathrm{Beta}(1,(n-2)/2)\) law: rotate the plane to the first two coordinate axes and use the ratio of the first two squared Gaussian coordinates to the sum of all \(n\). Thus the Haar probability \(1-a^2<Cs\) is \((Cs)^{(n-2)/2}\) for small \(s\). The density bound proves the stated sampled-plane estimate. Because \((n-2)/2>1\), this completes the fixed-dimensional assertion.
