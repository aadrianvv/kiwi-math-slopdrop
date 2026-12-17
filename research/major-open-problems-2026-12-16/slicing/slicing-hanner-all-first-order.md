# Every Hanner polytope passes the first-order isotropic Wulff test

Research manuscript, 17 December 2026. Companion to the [cube-bipyramid phase transition](slicing-hanner-bipyramid-local-phase.md) and [arbitrary-core instability](slicing-hanner-bipyramid-instability.md). This is NOT local maximality: the bipyramids over cubes of dimension at least seven satisfy the test here strictly apart from affine functions and nevertheless have an increasing second-order symmetric perturbation. The [existing products-of-crosses note, §1](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/slicing/slicing-cross-products.md#1-wulff-inequalities-and-convex-tests-on-faces) covers the special Cartesian product family; the argument here includes arbitrary alternating \(\ell_1\) and \(\ell_\infty\) Hanner decompositions.

For an origin-symmetric \(d\)-polytope \(K\), let \(\Sigma_K\) be its uniform covariance and put \(m_K(x)=x^{\mathsf T}\Sigma_K^{-1}x\). The assertion is that for every facet \(F\) of a Hanner polytope,
\[
 \int_F (m_K(x)-(d+2))\,g(x)\,dS(x)\ge0
\]
for all convex integrable \(g\) on the relative interior of \(F\), with equality exactly when \(g\) is affine there. In particular any usual Wulff first-order inequality obtained by weighting the facets by nonnegative constants holds. We use affine linear invariance: the weight is invariant, and uniform measure on a fixed facet changes by a constant Jacobian. Thus in steps involving different bodies each may first be put independently in covariance-\(I\) normalization.

## 1. Facet property implies uniform-body convex order

Assume the assertion for a centered covariance-\(I\) polytope \(K\). Any uniform-facet mean of \(\|x\|^2\) is \(d+2\) by the affine equality for constants. Its cone measure \(\nu_K\) also gives nonnegative integrals of \((\|x\|^2-(d+2))g(x)\) for convex \(g\), being a mixture of the uniform facet measures (cone-volume weights). For uniform \(Y\) in \(K\), decompose \(Y=R X\), \(X\sim\nu_K\) and \(R\) independent with density \(d r^{d-1}\), \(0\le r\le1\). The weight splits
\[
 \|Y\|^2-d = R^2(\|X\|^2-(d+2))+\bigl((d+2)R^2-d\bigr).
\]
The first term integrates nonnegatively against any convex \(g(Y)\), conditioned on \(R\), by the facet property. For the second, subtract a supporting affine function of \(g\) at the origin, harmless by symmetry and the zero mean of the weight. Now \(g\ge0,g(0)=0\) and \(r\mapsto E_X g(rX)\) is nondecreasing (each ray is), with limit zero at zero. The scalar bracket is strictly increasing with mean zero, so Chebyshev's integral inequality gives nonnegative covariance, strict unless the radial mean is constant. In that case nonnegativity implies \(g=0\) almost everywhere in \(K\) and hence on its interior. We obtain strict convex order against \(\|x\|^2-d\) for the uniform body, with equality only for affine \(g\). No boundary regularity is needed: for integrable convex tests first subtract the central tangent to make them nonnegative, then the displayed arguments use interior values and integrability of the bounded weights.

## 2. Product step

For a Cartesian product \(K=A\times B\), each facet is \(F_A\times B\) or \(A\times F_B\). The normalized weight in the first case splits as the facet weight in \(A\) plus the uniform-body weight in \(B\). Fubini applies the induction hypothesis and §1 in the conditional variables. Equality makes the test separately affine, hence affine: on interior patches mollify and use that the positive semidefinite Hessian has both diagonal blocks zero, forcing all mixed entries zero. Continuity extends the almost-everywhere slice statements to interior slices. The other type is identical.

## 3. Join step

Let \(K=A\oplus_1 B=\{(x,y):\|x\|_A+\|y\|_B\le1\}\) with dimensions \(a,b\) and \(d=a+b\). Facets are precisely the joins of facets \(F_A,F_B\), as is seen by polarity to \(A^\circ\times B^\circ\). The uniform law on a joined facet is \((t X,(1-t)Y)\), with independent \(X,Y\) uniform on the two chosen facets and \(t\sim\mathrm{Beta}(a,b)\). Indeed \(t\) is a linear coordinate on that facet given by the normalized exposing functional of \(F_A\), and its transverse simplex-factor Jacobian is a constant times \(t^{a-1}(1-t)^{b-1}\). The uniform body covariance has blocks \(c_A I,c_B I\) with
\[
 c_A=\frac{(a+1)(a+2)}{(d+1)(d+2)},\qquad
 c_B=\frac{(b+1)(b+2)}{(d+1)(d+2)} .
\]
For example the two cone radii and the radial slack in the body have \(\mathrm{Dirichlet}(a,b,1)\) law. The first radius squared has expectation \(a(a+1)/[(d+1)(d+2)]\), and the cone law on \(\partial A\) has covariance \((a+2)I/a\) by its own one-radius body decomposition. Signs kill the mixed block.

With \(A,B\) initially in covariance \(I\), the normalized facet weight exactly splits into
\[
 \frac{t^2}{c_A}(\|X\|^2-a-2)
 +\frac{(1-t)^2}{c_B}(\|Y\|^2-b-2)
 +Q(t),
\]
where
\[
 Q(t)=(d+1)(d+2)\left(\frac{t^2}{a+1}+\frac{(1-t)^2}{b+1}\right)-(d+2).
\]
The first two conditional terms integrate nonnegatively by the induction hypothesis. The quadratic \(Q\) is orthogonal to \(1,t\) for the Beta density, by its second and third moments, and has positive leading coefficient. Equivalently it is a positive multiple of
\[
 \frac{(t^{a+1}(1-t)^{b+1})''}{t^{a-1}(1-t)^{b-1}},
\]
since this is a quadratic with positive leading coefficient and the same two moment vanishings (both the weight and its derivative vanish at both endpoints). The averaged test \(t\mapsto E_{X,Y}g(tX,(1-t)Y)\) is convex, since each path is affine. Integration by parts twice proves its \(Q\)-integral nonnegative, with equality precisely when the averaged test is affine on \(0<t<1\).

For equality in all three terms, at almost every \(t\) the test is affine in \(X,Y\) separately, hence jointly, and the averaged test is affine in \(t\). Nonnegativity of every Jensen deficit along the individual affine paths in \(t\), together with zero average deficit, makes each path affine almost surely and hence everywhere in the relative interiors by continuity. The coefficients of the conditional affine function in \(X,Y\) are therefore themselves affine in \(t\), by evaluating at a fixed affinely spanning set of pairs. In true tangent coordinates \(v=t(X-X_0)\), \(w=(1-t)(Y-Y_0)\) and \(t\), the test is of the form
\[
 \gamma_0+\gamma_1t+(c_0/t+c_1)\cdot v+(d_0/(1-t)+d_1)\cdot w.
\]
Its \(v,v\) and \(w,w\) Hessian blocks vanish. Convexity and positivity of the Hessian kill the cross-block entries, forcing \(c_0=d_0=0\), so the test is affine. Blocks of dimension zero cause no problem. Conditional and radial IBP arguments for nonsmooth integrable convex tests follow by interior contraction and mollification (or positive second derivative measures on \(0<t<1\)); endpoint weights vanish to order at least two and the beta-weighted integrals are finite. Affine tests give equality in every term. This completes the join step.

The base interval has its two endpoint facets at normalized squared norm three, exactly \(d+2\); every test on a point is affine. Thus the two induction steps cover all Hanner polytopes. No claim is made that proper-face weights always have the stronger positivity needed for moving-domain local maximality, or that the first-order test alone implies it.
