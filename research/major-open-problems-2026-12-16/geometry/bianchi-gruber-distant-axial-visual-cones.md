# Ellipsoid rigidity from axially symmetric visual cones at infinity

Research draft, 18 December 2026. Let \(K\subset\mathbb R^d\), \(d\ge3\), be any convex body. A point \(p\notin K\) is an axial viewpoint if the solid cone \(\{p+\lambda(x-p):x\in K,\lambda\ge0\}\) is invariant under the orthogonal reflection in some line through \(p\), acting as identity on the line and as minus the identity on its orthogonal complement.

**Theorem.** If the set of directions at infinity of the axial viewpoints is the entire sphere, then \(K\) is an ellipsoid. Explicitly, for each \(u\in S^{d-1}\) it suffices that there are axial viewpoints \(p_j\) with \(|p_j|\to\infty\) and \(p_j/|p_j|\to u\); different directions may use unrelated sequences. No regularity, strict convexity or prior central symmetry is needed. Conversely every exterior point of an ellipsoid is an axial viewpoint. In particular a nonellipsoid misses some open set of axial directions beyond some finite radius.

[Bianchi–Gruber (1987), Conjecture 2, pp. 344–345](https://people.dimai.unifi.it/bianchi/lavori/bianchi_gruber_characterization_ellipsoids.pdf#page=1) asks for rigidity from one surrounding sphere-like surface and explicitly discusses the alternative hypothesis of all exterior viewpoints. The theorem answers this exterior-point variant without smoothness, and only needs directions at infinity. It does **not** prove their conjecture for a single bounded surrounding surface. Our line reflection is precisely their centrally symmetric appearance (compare the angle-bisector definition in [Morales-Amaya–Mondragón–Jerónimo-Castro, arXiv:2401.03983v2, p. 2](https://arxiv.org/pdf/2401.03983v2#page=2)). The latter work uses substantially stronger exact cone or pole data for single surfaces, and distinguishes the Bianchi–Gruber question. [Ódor–Gruber (1999)](https://doi.org/10.1007/s000130050414) had proved exterior-point rigidity for smooth bodies; their more precise theorem assumes \(C^4\) positive curvature but only all viewpoints sufficiently close to the body, as stated by [González-García–Jerónimo-Castro–Morales-Amaya–Verdusco-Hernández (2022), §1](https://arxiv.org/pdf/2107.14755#page=3). It is not a theorem about far-away sparse sequences, and the proof below does not use their local boundary expansion. Focused searches found no matching regularity-free distant-viewpoint result.

## 1. The axial constraint to first order

Let \(p=u/\epsilon\), \(|u|=1\), where \(\epsilon>0\) is small enough that \(1-\epsilon\,u\cdot x>0\) on \(K\). Put \(P_u x=x-(x\cdot u)u\). The perspective image on \(u^\perp\), with the ordinary origin as center of coordinates in that plane, is
\[
L_{\epsilon,u}=\left\{\frac{P_u x}{1-\epsilon\,u\cdot x}:x\in K\right\}.
\]
The generator corresponding to \(y\in L_{\epsilon,u}\) has direction \(\epsilon y-u\). Every such direction points strictly into the halfspace of negative scalar product with \(u\). If the cone is invariant under reflection in its axis, choose the unit vector on the axis pointing into the cone. It exists: average any interior cone vector not perpendicular to the axis and its reflected vector, giving a nonzero vector on the line in the cone; the opposite ray cannot be in the cone. Thus this axial unit vector is
\[
a=\frac{\epsilon c-u}{\sqrt{1+\epsilon^2|c|^2}},\qquad c\in L_{\epsilon,u}.
\]
Both \(y\) and \(c\) are uniformly bounded as \(\epsilon\downarrow0\), uniformly in \(u\). Under \(v\mapsto 2(a\cdot v)a-v\), the transverse component of \(\epsilon y-u\) becomes
\[
\epsilon\left(\frac{2(1+\epsilon^2 c\cdot y)}{1+\epsilon^2|c|^2}\,c-y\right);
\]
its \(u\)-component is \(1-2(1+\epsilon^2 c\cdot y)/(1+\epsilon^2|c|^2)=-1+O_K(\epsilon^2)\). Returning to perspective coordinates thus sends \(y\) to \(2c-y+O_K(\epsilon^2)\), uniformly. Since the induced map is a bijection of the image,
\[
h_{L_{\epsilon,u}}(v)-h_{L_{\epsilon,u}}(-v)=2c\cdot v+O_K(\epsilon^2)
\quad (v\in S^{d-1}\cap u^\perp).
\tag{1}
\]
Also \(h_{L_{\epsilon,u}}(v)=h_K(v)+O_K(\epsilon)\) uniformly, directly from the perspective formula.

For each limiting direction \(u\), use axial viewpoints with \(u_j\to u\) and \(\epsilon_j\downarrow0\). Subsequence convergence of their bounded \(c_j\), (1), and limits of unit \(v_j\in u_j^\perp\) approaching arbitrary \(v\in u^\perp\) imply that the odd support of \(P_u K\) is linear. Hence each orthogonal hyperplane projection is centrally symmetric. The odd homogeneous function \(o(v)=(h_K(v)-h_K(-v))/2\) is therefore linear on every linear hyperplane. Any two vectors and their sum belong to a common hyperplane when \(d\ge3\), so \(o\) is additive and linear everywhere. It follows that \(K\) has a center. Translate it to zero. This changes the actual viewpoints but not their axial symmetry or any of their limiting directions; in particular we do not assume, after translation, that the observation rays pass through the center.

## 2. Moving frames and the nonsmooth derivative constraint

Write \(h=h_K\) after centering and \(F(x)=h(x)^2/2\), a degree-two homogeneous function locally Lipschitz away from zero. Fix \(u\), and take a sequence of eligible \(u_j\to u\), \(\epsilon_j\downarrow0\) after the translation just performed. Because \(h\) is even, the uniform zeroth-order shadow estimate and (1) imply \(|c_j|\le C_K\epsilon_j\): test \(v\) in all unit directions of \(u_j^\perp\). Pass to a subsequence with \(c_j/\epsilon_j\to b\in u^\perp\). For \(v\in S^{d-1}\cap u^\perp\) at which \(h\) is differentiable in the ambient space, let \(v_j\in S^{d-1}\cap u_j^\perp\) tend to \(v\); it is not necessary to bound their relative speed.

Expand the optimized support expression:
\[
h_{L_{\epsilon_j,u_j}}(v_j)
=\max_{x\in K}\bigl[v_j\cdot x+\epsilon_j(v_j\cdot x)(u_j\cdot x)+O_K(\epsilon_j^2)\bigr].
\]
Choose one maximizing point for the unperturbed first term and one for the exact perturbed expression. All subsequential limits of either choice lie in the exposed face of \(K\) at \(v\), since \(v_j\to v\) and the perturbation tends to zero uniformly. This face is the singleton \(x(v)=\nabla h(v)\). The difference quotient after subtracting \(h(v_j)\) is squeezed between the perturbing terms at these two maximizers (divided by \(\epsilon_j\)), plus \(O_K(\epsilon_j)\). Hence it tends to \(h(v)\,u\cdot x(v)\). The negative direction gives the opposite limit, since \(x(-v)=-x(v)\) for the centered body. Thus (1) yields
\[
D_uF(v)=b\cdot v
\tag{2}
\]
at every such differentiability point in the equator.

The nondifferentiability directions of \(h\) have spherical measure zero, by local Lipschitz regularity, Rademacher and homogeneity. On the Stiefel manifold of orthonormal pairs \((u,v)\), equipped with its rotation-invariant probability measure, its projection to \(v\) is the uniform spherical law. By Fubini, (2) therefore holds for a.e. \(v\in S^{d-1}\cap u^\perp\) for almost every \(u\), with one vector \(b=b(u)\) for that \(u\). No measurability of the original choices of sequences is needed: on the full-measure set of such \(u\), the vector is uniquely given by
\[
b(u)=(d-1)\int_{S^{d-1}\cap u^\perp} D_uF(v)\,v\,d\sigma_u(v),
\]
where \(\sigma_u\) is the rotational probability measure on the equator, and we set the integrand to zero at nondifferentiability points. The right side is measurable and bounded by local Lipschitz regularity, and can define \(b(u)\) on all \(u\). For almost every Stiefel pair (2) holds with this measurable choice.

## 3. An elementary rigidity lemma for (2)

Take a smooth nonnegative approximate identity \(\psi_\eta\) on \(SO(d)\), relative to Haar measure, and \(F_\eta(x)=\int F(gx)\psi_\eta(g)\,dg\). This is smooth off zero, homogeneous of degree two, and tends uniformly to \(F\) on the sphere. For each fixed orthogonal unit pair \((u,v)\), \((gu,gv)\) is a uniformly distributed orthonormal pair under Haar measure. We may differentiate in \(u\) under the integral by bounded difference quotients near the sphere and almost-everywhere differentiability of \(F\) at \(gv\). Inserting (2) at the rotated pair gives for every \(u,v\) with \(v\perp u\)
\[
D_uF_\eta(v)=\left(\int g^{-1}b(gu)\psi_\eta(g)\,dg\right)\cdot v .
\tag{3}
\]
The coefficient is independent of \(v\), and homogeneity now gives equality on \(u^\perp\setminus\{0\}\), not just its unit sphere.

At any \(x\ne0\), let \(T=D^3F_\eta(x)\). Homogeneity of the Hessian gives \(T(x,\cdot,\cdot)=0\). For \(u\in x^\perp\), differentiate the linear restriction in (3) twice in \(u^\perp\) about \(x\): \(T(u,w,w)=0\) whenever \(w\perp u\). In particular the cubic \(w\mapsto T(w,w,w)\) on \(x^\perp\) has derivative zero in every tangential direction on its unit sphere. That sphere is connected when \(d\ge3\); the cubic is constant there and odd, so vanishes. Polarization together with the radial slot gives \(T=0\). Thus \(F_\eta\) is quadratic on the connected punctured space; its degree-two homogeneity removes any other polynomial terms. Uniform limits on the sphere of quadratic forms are quadratic, so \(F\) is quadratic and positive definite. The support \(h=\sqrt{2F}\) is exactly that of a centered ellipsoid. Reversing the translation proves the result.

For the converse, external cones of a Euclidean ball are right circular, and affine images of them are one nappe of a real nondegenerate quadratic cone of Lorentz signature. Orthogonal diagonalization supplies its negative eigendirection, whose line reflection preserves each nappe. The last stated corollary follows by compactness of directions: if arbitrarily far axial viewpoints occur in every neighborhood of every direction, selecting one in each shrinking cone supplies the hypothesis.