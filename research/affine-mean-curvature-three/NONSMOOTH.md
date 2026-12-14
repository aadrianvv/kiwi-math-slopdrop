# Quantitative uniqueness for nonsmooth enclosing bodies near a sphere

Research draft. Proposed proof, pending independent review. This is a strengthening of the [near-sphere theorem](NEAR-SPHERE.md). No upper bound on the curvature of the **container** is assumed. The neighborhood is in Hausdorff distance, not \(C^2\).

## 1. Statement

Fix \(n\ge2\) and \(1\le R<\infty\). Work in ambient \(\mathbb R^{n+1}\), writing \(B\) for its closed unit ball. Assume that at every boundary point \(y\) of the enclosing convex body \(K\) there is a unit vector \(\nu\) such that
\[
                       K\subset y-R\nu+RB.                            \tag{1}
\]
This is an enclosing tangent ball, not an interior rolling ball. It holds in particular for arbitrary full-dimensional intersections of balls of radius \(R\): the centers are bounded since every ball contains a fixed point of the intersection, and one can take their closure without changing the intersection. At every boundary point the maximum distance to the centers is \(R\), achieved by compactness, since a smaller maximum would give an interior point. Balls of radii \(\le R\) also suffice after increasing the radius at the tangent point, or by taking limits of the pairs of centers and radii.

**Theorem.** There exist \(\delta_0>0\) and \(C<\infty\) depending only on \(n,R\) such that if \(K\) satisfies (1) and \(d_H(K,B)\le\delta_0\), it has a unique affine-area maximizing subbody. The maximizer has a \(C^{1,1}\) boundary with uniform upper and positive lower curvature bounds a.e. For two such enclosures \(K,L\), the reciprocal radial functions \(p,q\) of their maximizing subbodies satisfy
\[
        \|p-q\|_{W^{2,2}(S^n)}^2\le C\,d_H(K,L).                       \tag{2}
\]
In fact, with \(h_K,h_L\) the **reciprocal radial functions** of the enclosures, and \(\mu_p,\mu_q\) their maximizers' reactions as below, the right hand side can be replaced by
\[
                  C\int_{S^n}|h_K-h_L|\,d(\mu_p+\mu_q).              \tag{3}
\]

We use the notation and results of [NEAR-SPHERE.md](NEAR-SPHERE.md). Specifically \(R_p=\nabla^2 p+pI\), \(\alpha=1/(n+2)\), the area is \(\mathcal A(p)=\int p^{-n}(\det R_p)^\alpha\), and the constraint is \(p\ge h_K\). We first prove that the maximizers, despite the rough obstacles, satisfy the same estimates
\[
                        aI\le R_p\le bI,\qquad a\le p\le b             \tag{4}
\]
for fixed \(0<a<1<b\) depending only on \(n,R\). All constants below can depend on these parameters.

## 2. Why the uniform Hessian argument survives

Consider any sequence as in (1) with \(d_H(K_j,B)\to0\), and arbitrary maximizers. The inner ball comparison, affine isoperimetric inequality, existence and spherical convergence from §2 of the near-sphere proof require no smoothness. The inclusions
\((1-\delta)B\subset K\subset(1+\delta)B\) hold for \(\delta=d_H(K,B)<1\) by support functions. On fixed lower graph disks, after rotations, both the maximizing graph \(u_j\) and the enclosing graph \(G_j\) converge locally uniformly to the sphere by the ball bounds. All subgradients converge locally uniformly to the spherical gradient by convexity, so the slopes are bounded, and the vertical thickness over compact subdisks stays bounded below. Every contact can be put in the middle of such a chart by rotating its radial direction; no choice of a continuous enclosing normal field is involved.

The bound \(\lambda[u_j]\le C\,dx\) on the Monge–Ampère measure from §2 of the near-sphere proof still holds. [Sheng, Trudinger and Wang, Lemma 3.2 and the estimate (3.12)](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=9) use only the maximization property for upward graph replacements, the section depth, interior distance, dimension and slope controls; that lemma precedes any use of a uniformly convex obstacle. The exclusion of the singular part by an upward replacement likewise uses no regularity of \(G_j\). The same fixed horizontal cuts have uniform clearance.

At contact \(y=(q,G_j(q))\), let \(\nu=(\nu',\nu_{n+1})\) be given by (1). It is an outward supporting normal, and its last component is strictly negative: the upper graph is separated at \(q\), and a horizontal supporting normal is impossible over the interior of the projection. Set \(s=-\nu_{n+1}>0\). Expanding the squared distance in (1) gives for all graph points \(Y=(x,G_j(x))\)
\[
 \nu\cdot(Y-y)\le-\frac{|Y-y|^2}{2R},\qquad
 G_j(x)\ge G_j(q)+\frac{\nu'}s\cdot(x-q)+\frac{|x-q|^2}{2R}.          \tag{5}
\]
In particular \(u_j\) has the same lower supporting paraboloid, with the same fixed coefficient at every contact. The section-volume proof of (4) in [NEAR-SPHERE.md, §2](NEAR-SPHERE.md#2-uniform-graph-setup) now applies with the affine part \(\ell_q\) in (5). It gives, without differentiating \(G_j\),
\[
         (2R)^{-1}|x-q|^2\le u_j(x)-\ell_q(x)\le C|x-q|^2             \tag{6}
\]
on a disk of fixed small radius. Thus \(u_j\) is differentiable at each contact and the slope of \(\ell_q\) is its unique gradient. Any other subgradient of \(G_j\) there would also support \(u_j\); consequently nonsmooth points of the obstacle cannot be contacts.

The free-interior argument of §§2–3 of the near-sphere proof needs exactly these controls. To specify the transfer:

* A free affine segment cannot end at a contact, by differentiability and (6), and a segment from the inner chart cannot reach its fixed outer boundary by strict convexity of the spherical limit. The star-shaped free neighborhoods and the compact convex sections in the cone argument are therefore unchanged. Free points are smooth locally uniformly convex.
* For a putative sequence of bad free points, the fixed-distance case, including charts with no contacts, is identical by spherical convergence. In the shrinking-distance case scale by distance to a nearest projected contact as in §3 there. The normalized graph \(U_j\) has the two-sided growth (5) of that section by (6) here. In the dual gaps (6) of that section a maximizing contact \(y\) has its unique supporting slope by (6) here and would give a gap at least \((2R)^{-1}|y-e_j|^2\ge(2R)^{-1}\). Thus the same fixed small dual sublevel lies over free points. The smooth dual determinant estimate, localization of the limiting dual sublevel, strict convexity of the primal limit near the unit-distance point, and the uniform interior estimates of §3 apply without any derivative of the enclosure. This proves the uniform free-side Hessian bounds.

For gluing across contacts one must replace the smooth-obstacle gradient estimate. In fact for any \(x\) near \(q\), any slope \(P\in\partial u_j(x)\), \(d=|x-q|>0\), and any unit \(v\), apply (6) at \(x+dv\) and the supporting inequality at \(x\) to get
\[
       d(P-Du_j(q))\cdot v\le C|x+dv-q|^2\le 4C d^2 .
\]
Take the supremum in \(v\). In particular gradients on the contact set are uniformly Lipschitz. Along every sufficiently short segment, use the free Hessian estimate up to the first contact and from the last contact, and the contact estimate between them. This gives a uniform local \(C^{1,1}\) bound. At a.e. contact the Hessian lower bound follows directly from (6) by the quadratic expansion. The parameter change in §3 of the near-sphere proof now proves (4). The proof by sequences gives fixed constants valid throughout a sufficiently small Hausdorff neighborhood at each fixed \(n,R\).

## 3. Quantitative control of the reaction coefficients

By (4), small nonnegative smooth increments of \(p\) are feasible, as are small increments of either sign with compact free support. Thus \(\mu_p=-D\mathcal A(p)\) is a nonnegative measure supported on \(\{p=h_K\}\). Its total mass is bounded by testing with 1. As before the derivative formula against \(C^{1,1}\) tests follows by smooth approximation uniformly and in \(W^{2,1}\).

Suppose \(d_H(K,B)\le\delta\) with \(\delta\) small. Let \(M\) be any maximizer. Comparison with the inner ball and the affine isoperimetric inequality yield \(|M|\ge |(1-\delta)B|\), since area of balls increases with radius. Thus the volume missing from \((1+\delta)B\) is \(O(\delta)\). Every supporting hyperplane of \(M\) cuts a cap of at most this volume off that outer ball. A cap of height \(t\le1\) has volume at least \(c t^{(n+2)/2}\) by slicing, so \(M\) contains \((1-C\delta^{2/(n+2)})B\). Consequently
\[
     \|p-1\|_\infty\le C\delta^{2/(n+2)},\qquad
     \|R_p-I\|_2^2\le C\delta^{2/(n+2)}.                              \tag{7}
\]
For the second inequality use (8) of the near-sphere proof at 1, the linearization \(D\mathcal A(1)[\phi]=-n(1-\alpha)\int\phi\), and \(\mathcal A(p)\ge\mathcal A(1)-C\delta\).

Write the reaction in the form
\[
 \mu_p(\phi)=m\int\phi+\int E_p^0\,\phi+\int E_p^2:\nabla^2\phi,
 \qquad m=n(1-\alpha)>0,
\]
by subtracting the derivative coefficients at 1 (the integral of the constant-coefficient trace Hessian vanishes). Those coefficients are smooth functions of \(p,R_p\) on the bounds (4), so (7) and uniform boundedness give
\[
        \|E_p^0\|_{n+2}+\|E_p^2\|_{n+2}
                      \le C\delta^{2/(n+2)^2}=:\eta_\delta            \tag{8}
\]
by interpolation with \(L^\infty\). Apply this simultaneously to \(p,q\) using the larger of the two Hausdorff errors.

## 4. A rate from contact-localized tests

Put \(z=q-p\), \(\epsilon=\|h_K-h_L\|_\infty\). We have \(z\ge-\epsilon\) on \(\operatorname{supp}\mu_p\) and \(z\le\epsilon\) on \(\operatorname{supp}\mu_q\). Thus
\[
              \mu_p((-z-\epsilon)_+^2)=\mu_q((z-\epsilon)_+^2)=0.
\]
Either \(C^{1,1}\) test \(\phi\) satisfies
\[
        |\phi|\le z^2,\qquad
        |\nabla^2\phi|\le C\big(|\nabla z|^2+|z|\,|\nabla^2 z|\big)
                         \quad\text{a.e.}
\]
by the chain rule, or by smoothing the positive-part square. In the derivative errors use Hölder with exponents \(n+2,\ 2(n+2)/n,\ 2\), and the Sobolev embedding \(W^{2,2}\hookrightarrow W^{1,2(n+2)/n}\) on the sphere. Adding the two tests therefore gives
\[
 m\int (|z|-\epsilon)_+^2\le C\eta_\delta\|z\|_{W^{2,2}}^2,
 \qquad
 \|z\|_2^2\le C\epsilon^2+C\eta_\delta\|z\|_{W^{2,2}}^2.              \tag{9}
\]

On the other hand, adding the two orientations of the uniform second variation inequality (8) of [NEAR-SPHERE.md](NEAR-SPHERE.md) gives
\[
  2c\|R_z\|_2^2
       \le -\mu_p(z)+\mu_q(z)+C\|z\|_2^2
       \le C\epsilon+C\|z\|_2^2.
\]
Here the first bound need not use global concavity, only uniform strict concavity in the matrix variable and bounded derivatives in the scalar variable. Since the full squared \(W^{2,2}\) norm is bounded by \(C(\|R_z\|_2^2+\|z\|_2^2)\), (9) absorbs for a sufficiently small fixed \(\delta_0(n,R)\). We obtain \(\|z\|_{W^{2,2}}^2\le C\epsilon\), in particular uniqueness for identical enclosures. The common inner ball implies \(\epsilon\le C d_H(K,L)\): the two Hausdorff inclusions imply \(K\subset (1+C d_H(K,L))L\) and the reverse. This proves (2).

For (3) use unshifted tests \((-z)_+^2,(z)_+^2\). Their reaction pairings are bounded by the integral of \(|h_K-h_L|^2\) against \(\mu_p+\mu_q\) by contact, and \(-\mu_p(z)+\mu_q(z)\) is bounded by the corresponding first-power integral. The squared difference is bounded by a constant times the absolute difference. The same absorption proves the refinement. \(\square\)
