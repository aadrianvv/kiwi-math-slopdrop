# Proportional width and brightness under one discrete axial symmetry

Let \(K,K_0\subset\mathbb R^d\), \(d\ge3\), be convex bodies with \(K_0\) centrally symmetric. Suppose their widths and their \(k\)-dimensional projection-volume functions are proportional, where \(2\le k\le d-1\). Translate \(K_0\) to be origin-symmetric and rescale it by the width ratio. Write \(a=h_{K_0}\) on \(S^{d-1}\), and \(h_K=a+f\). Then \(a\) is even and \(f\) odd. For \(e\in S^{d-1}\), write \(R_e(te+v)=-te+v\) for the reflection in \(e^\perp\).

**Theorem.** Suppose some \(e\) satisfies \(f(R_e u)=-f(u)\) on the sphere and \(a,f\) are \(C^2\) in a neighborhood of the equator \(S^{d-1}\cap e^\perp\). If the radius form \(B[a]=\nabla^2_Sa+aI\) is positive definite on the equator, then \(K\) and \(K_0\) are translates after the rescaling, hence originally homothetic. For \(k=d-1\), positivity need hold only at one critical point on the equator of the function \(u\mapsto df_u(e)\).

In particular, a constant-width body of constant \(k\)-brightness is a ball if its support is \(C^2\) near the equator of an axis and the body is invariant under the single axial involution
\[
U_e(te+v)=te-v,\qquad v\perp e,
\]
about that axis. In even ambient dimension \(U_e\) is orientation reversing; no continuous rotational symmetry is required. More generally, if \(K,K_0\) both have this symmetry, center their symmetries before taking the odd part: \(U_e=-R_e\) and oddness give the required anti-invariance. It is the odd part \(f\), not the even part \(a\), that must carry this symmetry.

## 1. Equatorial flattening

At every equatorial \(u\), the map \(R_e\) fixes \(u\) and acts on \(T_u S^{d-1}= (u^\perp\cap e^\perp)\oplus\mathbb R e\) by \(+I\oplus -1\). Thus \(f(u)=0\), and the isometry covariance of the spherical Hessian and anti-invariance give
\[
  R_e^* B[f]_u R_e=-B[f]_u.
\]
Only the mixed block between \(e\) and the tangent space to the equator can be nonzero. Put \(g(u)=df_u(e)\) on the equator. The constant ambient vector \(e\) is a parallel sphere-tangent vector along the equator (differentiate \(e\) in the ambient space and project to the tangent space). Hence \(dg_u(w)=\nabla^2_Sf_u(w,e)\) for \(w\) tangent to the equator. At an extremum of the \(C^1\) function \(g\) on the compact equator, \(dg=0\) and therefore \(B[f]=0\).

## 2. Brightness and equality

For \(k=d-1\), let \(\beta>0\) be the brightness ratio after rescaling. By the Cauchy projection formula and injectivity of the cosine transform on even finite sphere measures,
\[
\tfrac12(S_K+S_{-K})=\beta S_{K_0};
\]
this is an identity of surface-area measures, with no global regularity assumption. For instance, Howard–Hug, *Smooth convex bodies with proportional projection functions*, §3 (especially Proposition 3.5), give the Cauchy/cosine-transform calculation. Choose the equatorial critical point \(u_0\) from §1, or any of the stated critical points with \(B[a]_{u_0}>0\). At \(u_0\), the three radius forms for \(a+f,a-f,a\) agree and are positive definite. They are continuous, so positive definite on a small open neighborhood there. Their area-measure densities on that neighborhood are the corresponding determinants. Indeed the unique support point at a differentiable normal \(u\) is \(h(u)u+\nabla_Sh(u)\); its differential in the tangent directions is \(B[h]\), and a positive definite \(B[h]\) locally provides the surface chart with inverse the normal map. If the support point admitted a second distinct normal, along the normal-cone arc nearby it would admit all intermediate normals, contradicting local injectivity (antipodal normals at one point are impossible for a full-dimensional body). The Jacobian of the chart is \(\det B[h]\). Evaluating the continuous density identity at \(u_0\) thus gives \(\det B[a]_{u_0}=\beta\det B[a]_{u_0}\), so \(\beta=1\).

For every measurement subspace \(L\) of dimension \(k\), its projected gauge satisfies
\[
 K_0|L=\tfrac12\big((K|L)+(-K|L)\big)
\]
because the even part of \(h_K\) is \(a\) and orthogonal projection commutes with the central Minkowski symmetral. Once the common \(k\)-volume ratio is one, equality in Brunn–Minkowski makes \(K|L\) and \(-K|L\) translates (they have equal positive volume), so \(K|L\) is a translate of \(K_0|L\). The degree-one homogeneous extension of \(f\) is then linear on each such \(L\). Any two vectors lie in a \(k\)-subspace because \(k\ge2\), so this extension is additive on arbitrary pairs and is a global linear function. This proves the claimed translation.

## 3. The lower projection dimensions

For \(2\le k<d-1\), choose any \((k+1)\)-dimensional linear subspace \(W\) containing \(e\) and apply full brightness to \(K|W,K_0|W\). Their support functions are the restrictions to the totally geodesic \(S^{d-1}\cap W\). At its equator the assumed regularity and positive definiteness persist; a radius form restricts to the corresponding tangent subspace. The odd part still anticommutes with reflection in the equator because \(W\) contains \(e\). The original common \(k\)-projection ratio is the brightness ratio in \(W\), since a projection first to \(W\) and then to a subspace of \(W\) is the same as direct projection. The preceding argument thus shows this ratio is one. Apply the global Brunn–Minkowski step at the end of §2 on all \(k\)-subspaces.

## 4. Prior scope

Howard and Hug, [*Smooth convex bodies with proportional projection functions*, Proposition 1.4 and §6](https://people.math.sc.edu/howard/Reprints/width.pdf#page=2), proved the width/full-brightness result when both smooth bodies are bodies of revolution about a common axis, with the symmetric comparator of class \(C^2_+\), along with other projection-order cases. Their proof also uses equatorial curvature but derives diagonalization from continuous rotational symmetry. Our hypothesis is only an involution on the odd part and local regularity at the equator; the new step is forcing a common radius form at an extremum of the transverse derivative instead. Howard–Hug, [*Nakajima's problem: convex bodies of constant width and constant brightness*](https://arxiv.org/abs/math/0601499), treat lower orders by different methods under some hypotheses. Howard's [three-dimensional theorem](https://ralph-howard.com/Papers/Reprints/brightness.pdf) already settles the ordinary \(d=3\) constant-width case without the extra symmetry; that case is not new here. These claims are restricted symmetry results, not a proof of high-dimensional Nakajima for arbitrary \(K\).
