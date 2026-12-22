# Spherical seeds for Petty equilateral simplices in mixed coordinate block norms

Companion to *Petty simplices in radial block norms and in their open neighborhoods*. Research draft, 17 December 2026. Targeted internal proof and literature audit completed 22 December 2026; see S1090 review report. No external refereeing.

**Theorem.** The horizontal spaces in the radial block theorem may independently be Euclidean or \(\ell_{r_i}^{m_i}\), with \(2\le r_i\le p\). Thus for all finite \(p\ge2\), every \(\ell_p\)-sum of \(\ell_{r_i}^{n_i}\) blocks with \(2\le r_i\le p\) satisfies the Petty \(n+1\) lower bound, as does every norm in a sufficiently small Banach–Mazur neighborhood of each such mixed coordinate block norm. More generally one can use \(\ell_{q_i}(H_i,\mathbb R)\) as block \(i\) with \(1\le q_i\le p\) and \(H_i\) Euclidean or \(\ell_{r_i}^{n_i-1}\). Neighborhood robustness holds there when all \(q_i>1\).

## 1. A spherical and nondegenerate seed in \(\ell_r^m\)

For \(r\ge2\), take \(e_1,\ldots,e_m,-a\mathbf1\) with unique \(a>0\) solving \((1+a)^r+(m-1)a^r=2\). All distances are \(2^{1/r}\). The cases \(m=0,1\) are a singleton and a pair, with respective unit-edge seed radii 0 and \(1/2\); hence assume \(m\ge2\).

We show that its circumsphere about some \(t\mathbf1\) has radius strictly less than 1 before scaling the edges to one. Set \(b=m^{-1/r}\), \(c=b^{1/(r-1)}\). At \(a=b\) the defining left side exceeds 2 since \((1+b)^r>1+b^r\), so \(a<b\). At \(w=b(1-c)\) the left side is
\[
 [1+c^{r-1}(1-c)]^r+(1-b^r)(1-c)^r<2. \tag{1}
\]
To check (1), if \(1/2\le c<1\), then \(r c^{r-1}(1-c)\le(1-1/r)^{r-1}\le1/2\) (the first maximum is at \(c=1-1/r\), the last by Bernoulli with exponent \(r-1\)). Thus the two terms are bounded above by \(e^{1/2}\) and \(1/4\), summing to less than 2. For \(0<c\le1/2\) put \(d=c^{r-1}(1-c)\le1/4\). The derivative in \(r\) of \(r\log(1+d)\) is at most \(d(1+r\log c/(1+d))<0\), since \(2\log2>5/4\). Both terms of \([1+c^{r-1}(1-c)]^r+(1-c)^r\) are therefore nonincreasing for \(r\ge2\). Their value at \(r=2\) is \(2-2c^3+c^4<2\). Thus \(a>w\).

Let \(\delta=1-a/b<c\), \(t_0=b-a=b\delta\in(0,1)\). Then
\[
 (m-1)t_0^r=(1-b^r)\delta^r< c^{r-1}\delta=b\delta=t_0,\qquad
 (1-t_0)^r+(m-1)t_0^r<1=m(a+t_0)^r .
\]
At \(t=0\) the opposite strict inequality holds, since \(m a^r<1\). Choose \(t\in(0,t_0)\) with \((1-t)^r+(m-1)t^r=m(a+t)^r\). The two sides are exactly the norm powers of \(e_i-t\mathbf1\) and \(-a\mathbf1-t\mathbf1\), respectively, and the latter is strictly less than 1. Thus the translated, scaled unit simplex has common radius \(\varrho<2^{-1/r}\). It is affinely independent: the \(e_i\) are affinely independent in the sum-one hyperplane, while \(-a\mathbf1\) lies outside it.

The gradients of the norm at the centered vertices are affinely independent as well. Up to one common positive scale, the first \(m\) gradients are \(A e_i-C\mathbf1\), with \(A=(1-t)^{r-1}+t^{r-1}>0\) and \(C=t^{r-1}\), and the extra one \(-D\mathbf1\), \(D=(a+t)^{r-1}>C\). The sums of coordinates of the first \(m\) are all \(A-mC\), strictly greater than the last sum \(-mD\). Affine independence of the first \(m\) in their common hyperplane is immediate from \(A>0\).

Finally the distance map at this simplex has surjective differential. Translation and common scaling are harmless. At \(e_i\), every incident edge \(e_i-e_j\) has gradient proportional by one positive factor to \(e_i-e_j\), with coordinate sum zero. The edge to \(-a\mathbf1\) has positive coordinate sum in its gradient. Any symmetric equilibrium stress thus has zero weight on every edge to the extra point. The \(m-1\) remaining edge gradients at \(e_i\) are linearly independent, killing the other weights. This is precisely row independence of the distance differential. The same conclusions for a Euclidean horizontal seed are the usual regular-simplex facts.

## 2. Transferring the radial-block construction and stress proof

Horizontally in block \(i\) insert a unit spherical seed \(v_{i,1},\ldots,v_{i,n_i}\) as above, with norm radius \(\varrho_i<2^{-1/p}\): for a coordinate seed this follows from \(\varrho_i<2^{-1/r_i}\le2^{-1/p}\), and a Euclidean seed has radius less than \(1/\sqrt2\). The companion's choice of positive axial height, disjoint-block distance, and scalar equation for the last point depend only on the common radius, not the horizontal norm. They therefore apply unchanged. The affine independence check also uses only centered affine independence: in a linear relation of total coefficient zero and with zero horizontal projection, it suffices to know that every block's sum-zero coefficients must vanish; the axial and total equations first force all block sums to be zero. No assumption that the seeds are translated to their centroids is needed.

For \(q_i>1\) the horizontal norm in each block is smooth away from zero and the full distance-power map is continuously differentiable. In the companion stress proof the axial projections use only the common horizontal radii, so they again force every stress incident to the last point and every cross-group weight **sum** at a vertex to vanish. In the projection onto another group's horizontal space the contributing gradients are the norm gradients at its seed points multiplied by the same positive coefficient (since their norm radii and axial heights agree). Thus affine independence of these gradients and the zero weight sum force all individual cross-group weights to vanish. If that group consists of one point, its weight sum is the single weight. The remaining within-group stresses vanish by the horizontal seed differential. The local inverse plus Brouwer argument from the companion gives the open Banach–Mazur neighborhood for the general mixed blocks, with no smoothness needed on the trial norm.

This extends the explicit Hilbert-block construction rather than stating an independent result about every finite-dimensional \(L_p\) subspace. The standard \(e_i,-a\mathbf1\) equilateral seed before spherical shifting is classical (e.g. [Chen–Gui–Tang–Xiong (2022), §1](https://arxiv.org/pdf/2009.12512#page=2)); novelty claimed is the join, strict common-radius certification needed for the join, and its stress-stable mixed-block scope. No arbitrary \(p<2\), arbitrary unconditional block, or Kusner upper bound is claimed.
