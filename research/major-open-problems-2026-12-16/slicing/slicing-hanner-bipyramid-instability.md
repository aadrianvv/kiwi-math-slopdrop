# A first-order stationary Hanner bipyramid with an increasing second-order slicing deformation

Research manuscript, 17 December 2026. This is about isotropic constants, not Mahler volume. It is outside the already-public local-maximality family of Cartesian products of crosses. A focused search for Hanner bipyramids and local slicing found Kipp's necessary local conditions and Mahler theorems, not the assertion here; priority provisional.

Let \(p\ge2\), \(n=p+1\), and
\[
 K=\{(x,z)\in\mathbb R^p\times\mathbb R:\ |x_i|+|z|\le1\ \ (1\le i\le p)\}.
\]
This is the \(\ell_1\)-sum of a \(p\)-cube and a segment, hence Hanner; equivalently a symmetric bipyramid. Write \(F(B)=2n\log L_B\).

**Theorem.** This \(K\) satisfies every facetwise convex Wulff first-order inequality (strict apart from affine restrictions). Nevertheless, for \(p\ge7\) it is not a local maximum of \(L\) among centrally symmetric convex bodies. More precisely, if \(\sum_i a_i=0\), \(S=\sum_i a_i^2>0\), then
\[
 K_t=\{(x,z): |x_i|+(1+t a_i)|z|\le1\ \ (\forall i)\}
\]
is a symmetric full-dimensional perturbation and
\[
 F(K_t)-F(K)
 =\frac{t^2 S}{2}\frac{2(p^3-3p^2-22p-12)}{p(p-1)(p+1)(p+2)^2}+O(t^3).
 \tag{1}
\]
Thus the standard convex-sign first variation is not a sufficient local criterion even on explicitly Hanner polytopes.

## 1. First-order tests

Horizontal fibres of \(K\) are cubes of radius \(r=1-|z|\), with uniform \(r\) marginal density \((p+1)r^p\) on \([0,1]\). The covariance is diagonal, with
\[
 c_x=\frac{p+1}{3(p+3)}\quad\text{on horizontal coordinates},\qquad
 c_z=\frac{2}{(p+2)(p+3)}
\]
on the last coordinate (immediate by integrating \(r^2/3\) and \((1-r)^2\)).

On each facet the reference first-order weight is \(q(x,z)=|x|^2/c_x+z^2/c_z-(p+3)\), as in the convex Wulff test of the [products of crosses note, §1](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/slicing/slicing-cross-products.md#1-wulff-inequalities-and-convex-tests-on-faces). It is enough by symmetry to use the face \(x_1+z=1\). Parametrize it by \(r=1-z=x_1\), \(x_j=r y_j\) for \(j>1\), with \(y\in[-1,1]^{p-1}\) uniform and \(r\) independent with density \(p r^{p-1}\). This density follows from the affine height of the square-pyramidal (in higher dimensions, cubical-pyramidal) facet. Then
\[
 q=\underbrace{A r^2+B(1-r)^2-(p+3)}_{\bar q(r)}
     +\frac{r^2}{c_x}\sum_{j>1}(y_j^2-1/3),\qquad
 A=\frac{(p+2)(p+3)}{p+1},\quad B=\frac{(p+2)(p+3)}2.
\]
At fixed \(r\), integrating the box term against any convex test is nonnegative, by twice integrating along each coordinate using \(\partial_j^2(1-y_j^2)^2=12(y_j^2-1/3)\), whose value and first derivative vanish at endpoints. At fixed \(y\) the test is convex as a function of \(r\), since the corresponding path in the face is affine. The conditional mean \(\bar q\) equals
\[
 \frac{p+3}{2(p+1)}\,r^{1-p}\frac{d^2}{dr^2}\bigl(r^{p+1}(1-r)^2\bigr).
\]
Twice integrating in \(r\) against the marginal \(p r^{p-1}\) gives a nonnegative result, again with both boundary terms zero. Thus \(\int_F q g\ge0\) for every convex \(g\) on each facet, hence also with independently nonnegative normal weights in the first-order Wulff test. For continuous nonsmooth tests, contract to the facet interior and mollify; equivalently use positive distributional Hessians. The tests vanish on affine \(g\) (including constant tests).

For equality in both terms, the second derivatives in every cube coordinate must vanish in the interior, hence the \(y\)-restrictions are affine, using convexity to kill mixed Hessian entries. The radial second derivatives along the indicated affine lines also vanish, so for interior \(r\) the function is of the form \(c_0+c_1r+(a_0+r a_1)\cdot y\). In the true affine coordinates \((r,X=r y)\) this reads \(c_0+c_1r+(a_0/r+a_1)\cdot X\). The Hessian is positive semidefinite, its \(X,X\) block is zero, and therefore its \(r,X\) block vanishes; this forces \(a_0=0\). Thus \(g\) is affine. This equality refinement is not needed for the negative local example but makes the distinction from failure at first order explicit.

## 2. Exact second-order escape

On \(z\ge0\) put \(f=1-z\). The box halfwidths are \(l_i=f-t a_i z\), truncated at the first value of \(z\) where one halfwidth is zero; beyond that point the horizontal section is empty. The true integrals of volume, \(z^2\), and \(x_i^2\) differ from the formal polynomials integrated to \(z=1\) by \(O(t^{p+1})\) (and even smaller for \(x_i^2\)): the interval on which they differ has length \(O(|t|)\), and there all \(l_i=O(|t|)\). All matrices remain diagonal by coordinate reflections.

The product is \(\prod l_i=f^p-\tfrac12 S t^2 z^2 f^{p-2}+O(t^3)\) after integration (interpret this as polynomial expansion before integration, so no endpoint singularity). Multiplying by \(l_i^2\) for the \(x_i^2\)-moment gives through order two
\[
 f^{p+2}-2t a_i z f^{p+1}+t^2(a_i^2-S/2)z^2 f^p.
\]
Use \(\int_0^1 z^u(1-z)^v dz=u!v!/(u+v+1)!\). Denoting the raw centered coordinate moments by \(M_z,M_i\) and volume by \(V\), the normalized derivatives are
\[
 V'=M_z'=0,\quad V''/V=-\frac{2S}{p(p-1)},\quad
 M_z''/M_z=-\frac{12S}{p(p-1)},\quad
 M_i'/M_i=-\frac{2a_i}{p+2},\quad
 M_i''/M_i=\frac{2(2a_i^2-S)}{(p+1)(p+2)}.
\]
Thus \(F'=\sum_i M_i'/M_i=0\). In \(F=\log\det M-(p+3)\log V\), substitute these exact values and subtract \(\sum(M_i'/M_i)^2=4S/(p+2)^2\). This gives (1). The cubic numerator is positive at \(p=7\) (yielding \(5/2268\) before the factor \(t^2S/2\)), and strictly increasing for real \(p\ge7\), so every \(p\ge7\) is second-order unstable. The sign is negative for \(2\le p\le6\) in this direction alone; this does not prove local maximality at small \(p\) without testing all plane motions.

No global symmetric slicing conclusion is claimed.
