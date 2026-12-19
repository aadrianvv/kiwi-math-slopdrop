# Exact global convexity criterion for the equichordal tangent envelopes

**Research draft, 19 December 2026.** This is a companion to the [refutation](./aguilar-ayala-jeronimo-morales-tangent-equichordal-sections-not-spheres.md) and the [\(C^4_+\) rotational normal form](./aguilar-ayala-jeronimo-morales-tangent-equichordal-smooth-rotational-classification.md) for [Aguilar–Arteaga et al., Conjecture 2](https://arxiv.org/pdf/2308.02956v2#page=3). It removes the small-perturbation assumption in the endpoint gluing. A solution of the meridian ODE from those notes gives a unique global outer envelope, and its exact convexity criterion is \(\max_{\partial L}|\nabla c|\le1\) (strictly \(<1\) for positive principal curvatures). No new problem count is intended.

## 1. Statement

Let \(d\ge3\), let \(L\) have a compact \(C^4\) strictly positively curved boundary \(M\), and endow \(M\) with the induced metric and outward shape operator \(S=D n\). Let \(c>0\) be \(C^3\), \(p=\nabla_M c\), and suppose
\[
  S=a(I-p\otimes p/4),\qquad
  I+c\nabla_M^2c/4+p\otimes p/2=\mu S,\quad a>0.
  \tag{1}
\]
In particular \(|p|<2\). Define \(r(x,u)=\frac{c(x)}2(1+\langle p(x),u\rangle/2)\) for tangent unit \(u\). Then the endpoint image \(Y(x,u)=x+r(x,u)u\) is a single compact embedded \(C^2\) hypersurface surrounding \(L\). It is a radial graph from any point inside \(L\); write \(K\) for the radial solid it encloses. Its cut by the hyperplane tangent to \(L\) at \(x\) has radial function about \(x\) **exactly** \(r(x,\cdot)\). Moreover,
\[
 \begin{split}
 K\text{ is convex}&\quad\Longleftrightarrow\quad \max_M |p|\le1,\\
 K\text{ has strictly positive principal curvatures}&
                 \quad\Longleftrightarrow\quad \max_M|p|<1 .
 \end{split}
 \tag{2}
\]
The envelope is analytic when the inputs are analytic. Any outer convex body with these prescribed tangent radii must be this \(K\).

For the rotational family with \(g=\beta c^{-3}\sin\theta\), (2) gives an exact one-variable ODE test for which parameters are admissible: solve the stated meridian ODE on \([0,\pi]\) and require \(\sup g<1\) for the strictly positively curved pairs in the smooth normal form. Positivity holds with the non-strict criterion at the level of convexity only, not at the level of principal curvature.

## 2. Tangency fibres and global gluing

The differential rank computation of the principal counterexample is local and does not require perturbation. For \(V\in T_xM\) with \(\langle SV,u\rangle=0\) set \(W=V-\langle V,u\rangle u\); the identities (1) give
\[
        D_V r-\frac c{4r}\langle p,W\rangle=-\langle V,u\rangle,
        \tag{3}
\]
where \(D_V\) holds \(u\) covariantly parallel. Indeed \(\langle V,u\rangle=\langle p,V\rangle\langle p,u\rangle/4\), and the two terms in (3) combine to
\((c\nabla^2c/4+p\otimes p/2)(V,u)\). This yields \(d-2\) kernel vectors of \(D Y\), with base velocity \(V\) and angular velocity \(-W/r\). The rank is also at least \(d-1\): angular variations at fixed \(x\) give the \(d-2\) independent vectors \(rv+r_vu\) for \(v\in T_xM\cap u^\perp\). The variation with base velocity \(u\) and covariantly parallel \(u\) has nonzero component \(-r\langle Su,u\rangle n\) normal to that tangent hyperplane. Therefore the rank is exactly \(d-1\).

For any exterior \(y\notin L\), let \(\Sigma_y=\{x\in M:\langle y-x,n(x)\rangle=0\}\). This is a smooth connected \((d-2)\)-dimensional manifold. For connectedness, translate \(y\) to \(0\) and take a linear functional \(\ell>0\) on \(L\) by strict separation. The positive cone from \(0\) over \(L\), cut at \(\ell=1\), is a compact convex \((d-1)\)-body \(A\). Its boundary directions correspond exactly to rays touching \(L\), each with just one point of tangency by strict convexity. Indeed a supporting plane to \(A\) extends to a cone support through \(0\); conversely a support plane to \(L\) through \(0\) supports the cone. Thus \(x\mapsto x/\ell(x)\) is a continuous bijection \(\Sigma_y\to\partial A\), a homeomorphism by compactness, and \(\partial A\cong S^{d-2}\) is connected. Smoothness follows from transversality: the derivative on \(M\) of the tangency equation is \(\langle S(y-x),\cdot\rangle\ne0\) when \(y-x\) is a nonzero tangent vector.

On \(\Sigma_y\) put \(t=|y-x|,\ u=(y-x)/t,\ F_y=t-r(x,u)\). For a curve of velocity \(V\) there, \(\langle SV,u\rangle=0,\ t'=-\langle V,u\rangle,\ \nabla_V u=-W/t\). By (3),
\[
          F_y'=-\frac{c\,\langle p,W\rangle}{4tr}F_y .
          \tag{4}
\]
Thus one zero propagates along the whole connected tangency locus. If \(y\) is an endpoint, it is outside \(L\) (its tangent hyperplane intersects \(L\) only at \(x\)). Its whole fibre under \(Y\) is consequently the graph \((x,(y-x)/|y-x|)\), \(x\in\Sigma_y\), and is connected.

A proper map of constant rank with these connected fibres has an embedded image here. To verify the potentially global point, near each preimage of \(y\) the rank theorem maps a neighborhood into an embedded local \((d-1)\)-sheet and onto a neighborhood of \(y\) in that sheet. Whenever two such neighborhoods overlap at a point of the fibre, their image contains an open neighborhood of \(y\) in both sheets, so the two sheet germs agree. A finite cover of the compact connected fibre has connected overlap graph when overlaps are tested **on the fibre**, hence all germs agree. Compactness of the domain then gives a small enough neighborhood of \(y\) whose full preimage is contained in the union of those chart neighborhoods. Inside it the image is exactly the one local sheet. Thus the image is an embedded hypersurface without boundary (analytic in the analytic case). It is connected because the unit tangent bundle has connected base and connected fibres.

## 3. Radial projection and convexity

At \(y\) in the endpoint image, take a normal \(\nu\) to its common tangent space. For every \(x\in\Sigma_y\), \(\nu\cdot(y-x)\ne0\): the tangent space within the tangent hyperplane of \(L\) is precisely the span of the \(d-2\) angular derivatives above; the ray direction \(u\) is not in this span, and the extra meridian-type base derivative is transverse to that hyperplane. By connectedness of \(\Sigma_y\) orient \(\nu\) so \(\nu\cdot(y-x)>0\) on it. In the cone cross-section \(A\) from §2, every point is a convex combination of boundary points. The same strict linear inequality therefore holds for all rays from \(y\) into \(L\), and \(\nu\cdot(y-z)>0\) for every \(z\in L\). So the tangent hyperplane of the endpoint image misses \(L\).

Radial projection from a fixed \(o\in\operatorname{int}L\) is consequently a local diffeomorphism. The compact connected image maps properly onto the sphere (the image is both open and closed), so it is a connected covering of \(S^{d-1}\), which is simply connected for \(d\ge3\). It is a diffeomorphism. All endpoints are outside \(L\), so the resulting radial solid strictly contains \(L\). In the tangent hyperplane at \(x\in M\), any boundary point on the positive ray from \(x\) along \(u\) is an exterior \(y\) with \(x\in\Sigma_y\). Since it is an endpoint, (4) makes \(|y-x|=r(x,u)\). Thus there is exactly that one boundary point on the ray, and the cut has the prescribed radial description. Conversely any convex body with those tangent radii would have exactly the image as boundary: every point outside \(L\) lies on some supporting hyperplane of \(L\) (the function \(h_L(n)-y\cdot n\) has both signs on the normal sphere). This proves uniqueness.

For a fixed \(x\), on its tangent plane the prescribed cut has homogeneous gauge with spherical value \(H(u)= [R(1+t(u))]^{-1}\), \(R=c(x)/2\), \(t(u)=\langle p(x),u\rangle/2\). Its tangential Hessian as a homogeneous function, at unit radius, is
\[
 H I+\nabla^2_{\mathbb S}H
   = \frac{1+2t}{R(1+t)^2}I
           +\frac{2}{R(1+t)^3}\nabla_{\mathbb S}t\otimes\nabla_{\mathbb S}t .
 \tag{5}
\]
If \(|p|\le1\), all these gauges are convex, and if \(|p|<1\), they have positive tangential Hessian. If \(|p|>1\), at the direction opposite to \(p\) the second term is zero and the first coefficient is negative, so that tangent cut is nonconvex. If \(|p|=1\), the entire tangential Hessian vanishes at that direction; a transverse section of a positively curved outer surface could not do that.

It remains to pass positivity or nonnegativity in the planar hyperplane cuts to the outer surface. Fix any nonzero tangent vector \(v\) at an envelope point \(y\). The line \(y+\mathbb R v\) misses \(L\), as it lies in the tangent hyperplane at \(y\). Project onto \(v^\perp\): the projected point is outside the projected body. In that space of dimension \(d-1\ge2\), the support difference at the point has both signs on the connected normal sphere, and hence vanishes somewhere. Lifting that support hyperplane gives a hyperplane \(H_x\) supporting \(L\) at a contact \(x\) and containing the line. The cut boundary has at \(y\) the tangent directions \(T_y\partial K\cap H_x^{\rm lin}\) and contains the direction \(v\). Its outward normal in \(H_x\) is the projected \(\nu\), up to a positive factor (both point toward the positive component along the ray \(y-x\)). Thus its second form in direction \(v\), computed on a curve in that cut, is the outer second form times a positive factor. By (5) the latter is nonnegative for \(\max |p|\le1\) and positive for \(\max |p|<1\). This proves the claimed principal-curvature statement. For convexity, the radial gauge of the whole embedded enclosure has Hessian nonnegative in the tangent space of its level sets by this second-form conclusion; homogeneity makes the radial direction a null vector, so its Hessian is nonnegative everywhere off the radial origin. Along a line through the origin convexity follows from its negative and positive slopes on the respective rays. This proves convexity and completes the equivalences (2).
