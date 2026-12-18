# Melzak's coordinate-monotonicity question: a sharp dimension cutoff and arbitrary finite reversals

**Theorem.** For a nonempty compact convex \(K\subset\mathbb R^d\) not containing the origin, let \(u_p\) be the unique minimizer of \(\ell_p\) norm on \(K\), \(1<p<\infty\).
- In \(d\le2\) every coordinate of \(u_p\) is monotone in \(p\) (its direction may depend on \(K\) and the coordinate).
- In \(d=3\), for every finite list of distinct \(p_j>1\) and arbitrary signs \(\sigma_j\in\{-1,1\}\), there is a compact analytic strictly positively curved convex body entirely in the **positive orthant** and a level \(c>0\) such that \(\operatorname{sgn}((u_{p_j})_3-c)=\sigma_j\) for every \(j\). Thus the sequence at positive integer exponents can have arbitrarily many coordinate reversals. Nonmonotonicity persists in every \(d\ge3\) by adjoining fixed positive coordinates.

This answers Melzak's [*Problems connected with convexity* (1965), Problem (16), printed p. 568](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D8F67E2AFD2A9E1FF5474D2EA1D6DEDD/S0008439500054874a.pdf/problems_connected_with_convexity.pdf#page=4) negatively, and identifies the dimension where universal monotonicity changes. The original typesets ordinary coordinate powers for integer exponents, with no absolute value bars or sufficient assumptions guaranteeing convexity for odd powers outside the positive orthant. Our counterexamples satisfy its literal sum-of-powers formula and have unique minima on that orthant. The positive assertion in dimension at most two refers to the well-defined \(\ell_p\) interpretation, or the literal formula on the positive orthant. Focused searches for the numbered question and monotonicity of minimum-norm points across exponents located no exact prior; priority is provisional.

## 1. Two dimensions

Continuity of \(p\mapsto u_p\) follows by compactness, uniform convergence of the objectives \(\sum_i |x_i|^p\) as the exponent varies near any fixed \(p>1\), and strict convexity and uniqueness. In dimension one the optimizer is evidently independent of exponent. In dimension two, if \(u_p\) at some \(p\) has a zero coordinate or two equal absolute coordinate magnitudes, its norm-power gradient at that point for every \(q>1\) is a positive multiple of the gradient for \(p\). (The point is not the origin.) The convex first-order support inequality is then identical for all \(q\), so this point minimizes at all exponents. Otherwise continuity shows the signs and ordering of the two magnitudes stay fixed. Reflect and permute coordinates once to write \(u_p=(a_p,b_p)\) with \(a_p>b_p>0\) for every exponent.

If \(p<q\) and \(a_q>a_p\), then \(b_q<b_p\), since otherwise \(u_p\) would have a strictly smaller \(q\)-objective. Put \(v=u_q-u_p\). The support inequalities for the \(p\)-gradient at \(u_p\) and the \(q\)-gradient at \(u_q\) imply
\[
           (a_q/b_q)^{q-1}\le\frac{b_p-b_q}{a_q-a_p}
                            \le(a_p/b_p)^{p-1}.
\]
But \(a_q/b_q>a_p/b_p>1\), contradiction. Thus \(a_q\le a_p\), and then \(b_q\ge b_p\) since otherwise \(u_q\) would have strictly smaller \(p\)-objective. Undo the reflections and permutation.

## 2. Prescribe reversals in three dimensions

Take the planar disk \(C=\{(x-A)^2+(y-B)^2\le1\}\) with \(A=5,B=2\), entirely in \(x>y>0\). Let \(v_j\) be the unique minimizer of \(x^{p_j}+y^{p_j}\) on \(C\). It lies on the circle, since the gradient is nonzero. These circle points are all distinct: if one point optimized at two distinct exponents, the two objective gradients there would both be along the same inward radius; their component ratios \((x/y)^{p_j-1}\) are different. Choose a real polynomial \(g(x,y)\) with \(g(v_j)=\sigma_j\), e.g. interpolate in a linear coordinate that separates the finite list of points.

Fix \(z_0=3\) and for a sufficiently small \(\varepsilon>0\) define
\[
     U=\{(x,y,z):(x-A)^2+(y-B)^2+
                        (z-z_0-\varepsilon g(x,y))^2\le 1\}.
\]
This is an analytic positively curved convex body entirely in the positive orthant. In detail it is contained in the fixed box \([4,6]\times[1,3]\times[1,5]\) for \(\varepsilon\sup_C|g|<1/2\). The defining function has Hessian uniformly tending to \(2I\) on that whole box as \(\varepsilon\to0\), so its Hessian is positive definite there and the sublevel set is convex (the segment between any two of its points stays in the box). Its boundary is a regular analytic level: writing \(w=z-z_0-\varepsilon g\), if \(w\ne0\) the \(z\)-derivative is nonzero; if \(w=0\), the planar displacement has norm one, giving a nonzero planar gradient. Positive definiteness of the Hessian gives strictly positive principal curvatures. The planar projection is exactly \(C\); over \(v_j\) the vertical fiber is the singleton at height \(z_0+\varepsilon\sigma_j\).

Now set \(K_\delta=\{(x,y,\delta z):(x,y,z)\in U\}\) for \(\delta>0\). This invertible linear scaling preserves analytic boundary, positive curvature, and positivity of coordinates. In the unscaled \(U\)-coordinates the \(p_j\)-objective is \(x^{p_j}+y^{p_j}+\delta^{p_j}z^{p_j}\), converging uniformly to \(x^{p_j}+y^{p_j}\) as \(\delta\downarrow0\). The latter has a **unique** minimizer on \(U\), namely the point over \(v_j\) in its singleton fiber. Hence the true minimizers converge in the unscaled variables to those singleton points. One sufficiently small \(\delta\) works at every prescribed exponent, giving exactly the desired signs relative to \(c=\delta z_0\).

For a smaller explicit counterexample, the positive line segment \((1,2,3)+t(9,-7,2)\), \(|t|\le1/100\), suffices without a body assumption: the directional derivatives of the \(p\)-th norm power at \(t=0\), divided by \(p\), are \(1,-1,7\) at \(p=2,3,4\), respectively. The strictly convex objectives minimize at a negative, positive, and negative \(t\) in those three cases, so the first coordinate is not monotone.
