# Radial means can reverse their order from every section to the body

Research draft, not externally refereed.

**Theorem.** In every \(d\ge3\) there is an arbitrarily near-ball real-analytic convex body \(K\subset\mathbb R^d\) of positive curvature and two interior points \(a,b\) such that the mean radial function of \(K\cap H\) about \(a\) is strictly smaller than about \(b\) for every proper affine subspace \(H\) through \(a,b\) of dimension at least two, but the full body's mean is strictly larger about \(a\). On the line through \(a,b\) there is equality. The construction is a body of revolution. This gives a negative answer to [Herburt, *Open Problem Session*, Banach Center Publ. 84 (2009), no. 7, p. 219](https://www.impan.pl/shop/media/volume_intro/bc84-0-003.pdf#page=3), which asks the implication from hyperplanes to the body. The cited [Herburt–Moszyńska–Peradzyński (2005)](https://doi.org/10.1007/s11040-005-2968-4) concerns radial centers of a body and their continuity and additivity; the pointwise comparison across sections is the 2009 question.

More generally fix \(d\ge2\) and a real moment order \(p\). Compare the spherical integrals of \(\rho^p\) at \(a,b\), using the same exponent in each dimension and restricting to interior points. If \(p=0\) or \(p=d\), the full-body integral is independent of the interior point. For every other \(p\), the hypothesis with **all** proper affine subspaces through \(a,b\), not just hyperplanes, is insufficient: the full-body ordering can be reversed, with equality in section dimension \(p\) if \(p\) is a positive proper integer, and strict inequalities in every other section dimension.

## 1. A boundary-shell formula

Fix a unit axis \(e\), choose an odd polynomial \(F\), and for small positive \(\varepsilon\) take
\[
 K_\varepsilon=\{r u: u\in S^{d-1},\ 0\le r\le 1+\varepsilon F(u\cdot e)\}.
\]
This is a real-analytic positive-curvature convex body for sufficiently small \(\varepsilon\): its homogeneous gauge \(|x|/(1+\varepsilon F(x\cdot e/|x|))\) is \(C^2\)-close to the Euclidean norm on the unit sphere, with positive definite Hessian on the transverse space and zero radial Hessian; homogeneity and positivity give global convexity and a positively curved level surface. Choose \(a=s e,\ b=-s e\) with \(0<s<1/4\). Every affine \(m\)-plane through \(a,b\) is linear, contains \(e\), and has the same section \(K_{\varepsilon,m}\) up to axial rotations. Put
\[
 J_{m,p}(\varepsilon,c)=\int_{S^{m-1}}\rho_{K_{\varepsilon,m}-c}(u)^p\,d\sigma_m(u).
\]
For \(m=1\) this is the sum over the two directions. For all real \(p\), taking differences from the unit ball and using polar coordinates around \(c\) gives
\[
 J_{m,p}(\varepsilon,c)-J_{m,p}(0,c)
   =p\int_{S^{m-1}}\int_1^{1+\varepsilon F(u\cdot e)}
              |r u-c|^{p-m} r^{m-1}\,dr\,d\sigma_m(u).
 \tag{1}
\]
Indeed \(\rho_\varepsilon^p-\rho_0^p\) is \(p\int_{\rho_0}^{\rho_\varepsilon}r^{p-1}\,dr\); the signed difference of the two domains lies away from \(c\), so the identity is valid also for negative \(p\). The last integral uses polar coordinates around zero on the signed shell. If \(p=0\) the identity is trivial.

By symmetry the difference \(J_{m,p}(0,a)-J_{m,p}(0,b)\) is zero. Differentiate the other part in \(\varepsilon\) at zero, and write \(t=u\cdot e\). Uniform Taylor expansion in \(s\) on \(|t|\le1\) gives
\[
\begin{aligned}
 \partial_\varepsilon\!\left[J_{m,p}(\varepsilon,a)-J_{m,p}(\varepsilon,b)\right]_{\varepsilon=0}
 &=p\int F(t)\big[(1+s^2-2st)^{(p-m)/2}
                    -(1+s^2+2st)^{(p-m)/2}\big]\,d\sigma_m(u)\\
 &=2p(m-p)s\int F(t)t\,d\sigma_m(u)+O(s^3).
\end{aligned}
\tag{2}
\]
The difference is odd in \(s\), so the Taylor error shown is uniform for the finitely many \(m=1,\ldots,d\).

## 2. The original radial mean and general moments

For \(p=1\), take \(F(t)=ct-t^3\) with \(3/(d+2)<c<3/(d+1)\). For \(\sigma_m\)-uniform \(u\), \(\mathbb E t^2=1/m\), \(\mathbb E t^4=3/[m(m+2)]\). Thus the leading coefficient in (2) is strictly negative for \(2\le m<d\) and strictly positive for \(m=d\). Fix one sufficiently small \(s>0\) to keep all the signs, then choose \(\varepsilon>0\) sufficiently small and use differentiability in (1). In dimension one, \(\rho(+e)+\rho(-e)\) is the length of the axial interval and independent of center. This proves the original assertion, including the stronger lower-dimension comparisons.

For the stated general moment extension, \(J_{m,0}\) is constant, and \(J_{m,m}=m\,\operatorname{vol}_m(K_{\varepsilon,m})\) by the polar volume formula. For each \(m\) with \(p(m-p)\ne0\) we can prescribe an arbitrary desired sign of \(\int F(t)t\,d\sigma_m\) simultaneously. Namely let \(F(t)=t\sum_{k=0}^{d-1} a_k t^{2k}\). The normalized moments
\[
 \mathbb E_m[t^{2k+2}]
   =\frac{(2k+1)!!}{m(m+2)\cdots(m+2k)}
 \qquad(m=1,\ldots,d)
\]
follow from the usual rotationally invariant sphere moments (also valid on \(S^0\)). Multiplying the row of this \(d\times d\) matrix by \(m(m+2)\cdots(m+2d-2)\) gives evaluations of a polynomial basis of degrees \(d-1-k\) at the distinct numbers \(m=1,\ldots,d\). Hence the moment matrix is invertible. For \(p\ne0,d\) prescribe signs so that the coefficient in (2) is negative in each proper dimension other than \(m=p\) and positive in the ambient dimension. Again fix small \(s\), then small \(\varepsilon\). At \(m=p\) there is exact equality by the polar volume formula. This also proves that the two trivial full-body orders are the only orders for which the general implication holds.

## 3. Opposite movements of the radial centers

For the specific polynomial in the radial-mean case, the center maximizing \(J_{m,1}\) in each section of dimension \(m\ge2\) moves along the axis with initial velocity \(c-3/(m+2)\) as \(\varepsilon\) increases from zero. Thus the centers of **all** proper meridian sections move to one side while the ambient center moves to the other. To see this, for fixed \(|c'|<1/4\) the ball radial length is \(-c'\cdot u+\sqrt{1-|c'|^2+(c'\cdot u)^2}\), so its mean has Hessian \(-|S^{m-1}|(m-1)I/m\) at zero. The shell in (1) is smooth jointly in \((\varepsilon,c')\) there, and its mixed derivative in \(\varepsilon\) and axial center coordinate is \((m-1)\int F(t)t\,d\sigma_m\). The local critical point and its slope follow by the implicit function theorem and rotational symmetry. This is the unique global maximizer: for every direction the radial length is concave in the base point by convexity, and along any distinct pair the inequality is strict for directions not parallel to their difference, by strict convexity of the body. Thus the average is strictly concave for \(m\ge2\).
The uniqueness of the radial maximizer for the individual concave increasing profiles is already given by Herburt, Moszyńska and Peradzyński (2005), Theorem 3.1, cited above. The new assertion is the opposite ordering between the body and its section.
