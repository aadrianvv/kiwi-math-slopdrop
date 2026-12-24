# Curvature and corner tests for positive multifocal limits

Research draft, 18 December 2026. Geometric consequences of the [Erdős–Vincze closure criterion](erdos-vincze-multifocal-ellipse-closure.md), not a separate open-problem closure. These apply to Hausdorff limits with **positive** focus weights (the signed case is different). For finite planar weighted foci, the occurrence and angles of corners have earlier been studied, e.g. [Gabdulkhakova–Kropatsch, 2021](https://www.prip.tuwien.ac.at/people/krw/more/papers/2021/CIARP/Gabdulkhakova2021a.pdf). Our statements concern the whole Hausdorff closure, including foci escaping to infinity, and higher-dimensional normal cones.

Write an approximable full-dimensional body as \(\{F\le c\}\) by the closure criterion. Thus its defining convex function \(F\) is (up to affine terms) a positive average of the normalized kernels \(G_y\) for finite foci \(y\) and of \(G_{\infty u}(x)=\frac12(|x|^2-(u\cdot x)^2)\) at infinity. In the unnormalized finite-focus representation use the measure \(\mu\) with \(\int(1+|y|)^{-1}d\mu(y)<\infty\).

## 1. Round normal caps and countable prescription

At a boundary point \(x\) remove the finite focus atom of mass \(m=\mu(\{x\})\). Every remaining normalized kernel is differentiable at \(x\). Its Lipschitz constant on each fixed compact neighborhood is uniformly bounded over all finite and infinite foci: for large \(|y|\) the derivative of \(|x-y|+\langle x,y/|y|\rangle\) is \(O(1/|y|)\) there, canceling the normalizing factor. Thus dominated convergence of the difference remainders gives a Fréchet differentiable remainder. Write \(g\) for its gradient including the affine part. The subdifferential is \(g+mB\), and \(|g|>m\), since otherwise \(x\) would minimize \(F\), whereas \(F(x)=c\) is strictly above the value at interior points.

The tangent cone of \(K\) at \(x\) is
\(\{w:g\cdot w+m|w|\le0\}\). Indeed the strictly negative directions enter \(K\) by the expansion above; the strictly positive directions are outside the tangent cone by subgradient support inequalities, and the nonpositive cone is the closure of the negative one by adding a small strictly inward direction and using sublinearity. By polarity the normal cone is the conical hull of \(g+mB\) (already closed since the ball stays a positive distance from zero). Its unit directions form the round cap about \(g/|g|\) with half-angle \(\arcsin(m/|g|)\), with the convention of a singleton at \(m=0\). In particular multiple normals occur exactly at the boundary atoms, at most countably many, and no nonsmooth ridge is possible.

Conversely any finite or countably infinite set of distinct directions \(u_i\) on the sphere is exactly the set of corner directions from the origin of some strictly convex body in the closure, arbitrarily close to the unit ball. Choose positive weights \(m_i\) with total \(M<1/10\). For \(r\in[1/2,1]^I\) define
\(F_r(x)=|x|+\sum_i m_i |x-r_i u_i|\).
Map \(r\) to the radial exit radii of its level-one body along \(u_i\). Along each such ray the function is below one at \(1/2\), at least one at 1, and increases with slope at least \(1-M\) in the finite-increment sense, by the triangle inequality. Changing \(r\) changes values by at most \(M\|r-r'\|_\infty\), so this map contracts by \(M/(1-M)<1\) on the complete product with its sup norm. At its fixed point all the prescribed foci \(r_i u_i\) lie on the boundary, and the only other atom is the origin strictly inside. This positive finite-measure potential is in the closure by the main criterion. The body is strictly convex: distinct boundary points lie on different rays, so \(|x|\) gives a strict midpoint inequality. At \(t=1-2M\) along any ray the value is at most \(t+M(t+1)<1\), so these bodies tend to the unit ball as \(M\to0\). The empty prescribed set is realized by the ball.

## 2. A pointwise sharp curvature obstruction

Suppose \(d\ge3\) and \(x\) has a quadratic tangent graph, with outward normal \(n\) and second fundamental form \(H\) on the tangent plane \(T\), of dimension \(k=d-1\). Its principal curvatures obey
\[
(d-2)\lambda_{\max}(H)\le \operatorname{tr}H .
\tag{1}
\]
The condition is nontrivial from \(d=4\) on. For a unit \(v\in T\), restrict each kernel to the affine tangent plane and apply \(L_v=\Delta_T-(k-1)\partial_{vv}\). Away from its focus, the result for a finite normalized kernel is \((1+|y|)/|z-y|\) times
\[
1-|p|^2+(k-1)(p\cdot v)^2\ \ge0,
\qquad p=\operatorname{proj}_T\frac{z-y}{|z-y|}.
\]
For an infinity kernel the same expression holds with \(p=\operatorname{proj}_T u\), without the prefactor. At a finite focus on the plane the Hessian is locally integrable and has no delta term for \(k\ge2\): the first derivative is bounded and the omitted integration-by-parts boundary has area \(O(\epsilon^{k-1})\). Thus \(L_vF\ge0\) on the tangent plane in distributions by testing and integrating the normalized kernels (which are jointly bounded on compact \(z\)-sets).

By the first section, the unique normal at \(x\) gives \(\partial F(x)=\{a n\}\) for \(a>0\). All subgradients at nearby points converge to \(a n\), by local boundedness and the closed graph. The boundary graph point corresponding to \(w\in T\) is \(p_w=x+w-(H[w,w]/2+o(|w|^2))n\). Apply the two subgradient bounds to \(F(x+w)-F(p_w)\), with subgradients at these two points. Since \(F(p_w)=c\) and \(x+w-p_w=(H[w,w]/2+o(|w|^2))n\), this gives
\(F(x+w)-c=a H[w,w]/2+o(|w|^2)\).
Rescale this expansion by \(w\mapsto\epsilon w,\ F-c\mapsto\epsilon^{-2}(F-c)\); the locally uniform limit is the quadratic displayed, and \(L_v\) nonnegativity survives distributionally. Thus \(a(\operatorname{tr}H-(k-1)H[v,v])\ge0\), proving (1).

This is sharp for a curvature list at one point. If \(H>0\) obeys (1), put \(M=\lambda_{\max}(H)\) and append the normal eigenvalue \(M\) to obtain \(Q=\operatorname{diag}(H,M)\). Then \((d-1)\lambda_{\max}(Q)\le\operatorname{tr}Q\), so \(Q\) is allowable in the pure infinity part of the criterion. The compact ellipsoid
\(\{\frac12(w^\top H w+M z^2)+z\le0\}\)
has second fundamental form \(H\) at the origin. This says nothing about global sufficiency of (1).

A local equality in (1) for a direction \(v\) at a point \(x\) with unique normal requires, up to zero mass, **every** finite focus \(y\) to lie in the affine tangent plane and \(y-x\perp v\), and every infinity direction \(u\in T\cap v^\perp\). In fact no finite atom sits at \(x\). If any positive mass gave a strictly positive kernel value of \(L_v\) at \(x\), a compact positive-mass subset away from \(x\) would give a uniform positive lower bound near \(x\), contradicting the zero quadratic limit after rescaling. To include neighborhoods of infinity in this argument, the displayed kernel expression for finite \(y\) converges to its infinity counterpart uniformly on bounded \(z\)-sets as \(y\) tends to \(\infty u\), directly by the normalized Hessian formula. The zero locus of the nonnegative kernel is precisely the specified one.

## 3. Thin oblate ellipsoids: exclusions versus a sufficient range

Take equatorial semiaxes \(R\) and polar semiaxis \(b\le R\) in dimension \(d\ge3\), and put \(q=(d-2)/(d-1)\). At any equatorial point the curvatures are \(R/b^2\) in the polar direction and \(1/R\) of multiplicity \(d-2\). Therefore for \(d\ge4\),
\[
 b/R\le \sqrt{(d-3)/(d-2)}\quad\Longrightarrow\quad\text{not approximable}.
\tag{2}
\]
The strict case follows from (1). At equality every equatorial point saturates (1) for the polar direction \(v\). Two opposite tangent planes rule out all finite-focus mass by the local equality condition. A finite set of equatorial normals spanning the equatorial directions then rules out every infinity direction perpendicular to all these normals and to \(v\). This contradicts the nonzero normalized focus measure.

There is also the following dual obstruction in every \(d\ge3\):
\[
 b/R\le \sqrt{[1+q(\sqrt2-1)]^2-1}\quad\Longrightarrow\quad\text{not approximable}.
\tag{3}
\]
Use as the separating measure of the main criterion the uniform equatorial probability minus the probability on two antipodal poles. It annihilates affine functions. For a finite focus \(y\) at distance \(s>0\) from the origin, the antipodal mean distance on radius \(R\) is
\(\big(\sqrt{s^2+R^2+2sR\sqrt t}+\sqrt{s^2+R^2-2sR\sqrt t}\big)/2\)
with \(t\) the squared directional cosine. This is strictly concave in \(t\), as seen by squaring to obtain \((s^2+R^2+\sqrt{(s^2+R^2)^2-4s^2R^2t})/2\), and is bounded below by its endpoint chord between \(\sqrt{s^2+R^2}\) and \(\max(s,R)\). The equatorial mean of \(t\) is at most \(1/(d-1)\). Thus the equatorial mean distance is **strictly** above \(L(s)=q\sqrt{s^2+R^2}+(1-q)\max(s,R)\): if the focus has no equatorial projection its \(t\) is zero, giving strict slack from the mean bound; otherwise \(t\) is strictly interior almost everywhere. The polar mean is at most \(\sqrt{s^2+b^2}\) by concavity of the square root.

The minimum of \(L(s)^2-s^2\) on \(s\ge0\) is at \(s=R\). Below \(R\) its derivative is \(2s(qL(s)/\sqrt{s^2+R^2}-1)\le0\); above \(R\), putting \(D_s=\sqrt{s^2+R^2}-s\), the expression is \(qR^2-q(1-q)D_s^2\), increasing. Thus (3) makes every finite-focus distance test positive, including \(s=0\) directly since \(b<R\). For the infinity tests the equatorial quadratic mean of \(|x|^2-(u\cdot x)^2\) is at least \(qR^2\) and the polar mean at most \(b^2\). The square of the displayed normalized threshold in (3) is strictly below \(q\), so these tests are positive as well. The dual criterion applies.

In the other direction, whenever \(b/R\ge\sqrt{(d-2)/(d-1)}\), the ellipsoid itself is represented by a pure quadratic infinity potential: \(Q=\operatorname{diag}(R^{-2},\ldots,R^{-2},b^{-2})\) meets \((d-1)\lambda_{\max}(Q)\le\operatorname{tr}Q\). Neither this sufficient range nor (2)–(3) classifies the intervening axes ratios.
