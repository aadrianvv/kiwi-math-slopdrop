# Simultaneous Robin nonconcavity at every prescribed finite collection of excited levels

This is a companion to the second-eigenvalue counterexample to [Laugesen's 2019 Conjecture C, p. 7](https://arxiv.org/pdf/1905.07658#page=7), which concerns only the second eigenvalue. The additional claim is that one domain works simultaneously for any prescribed initial finite list of excited levels.

**Theorem.** Fix a dimension \(d\ge2\), an integer \(M\ge2\), and three positive parameters \(a_1<a_2<a_3\). There is a bounded \(C^\infty\) positively curved convex domain \(\Omega\subset\mathbb R^d\) for which
\[
 \lambda_j(\Omega;a_2)
 <
 (1-t)\lambda_j(\Omega;a_1)+t\lambda_j(\Omega;a_3)
 \quad\text{for every }2\le j\le M,\qquad
 t=\frac{a_2-a_1}{a_3-a_1}.
\]
Eigenvalues of the constant-parameter Robin Laplacian are ordered with multiplicity. The domain depends on \(M\) and the triple. No assertion is made for infinitely many levels of one domain.

## 1. Every excited Neumann branch has positive curvature at zero

Write \(\gamma_{k+1}(b)\) for the \((k+1)\)-st eigenvalue of the Neumann interval operator \(-d^2/dx^2-2bx\) on \((0,1)\), \(k\ge1\). With \(e_0=1\), \(e_k=\sqrt2\cos(k\pi x)\) and \(A_{jk}=\langle e_j,xe_k\rangle\), bounded analytic perturbation of the simple eigenvalues at \(b=0\) gives
\[
 \gamma_{k+1}''(0)=\frac8{\pi^2}\sum_{j\ge0,\ j\ne k}
                   \frac{|A_{jk}|^2}{k^2-j^2}. \tag{1}
\]
The same formula follows by differentiating the eigenvector once in the orthogonal complement and differentiating its eigenvalue twice. For \(j,k\ge1\), \(j\ne k\), cosine multiplication and \(\int_0^1x\cos(l\pi x)\,dx=((-1)^l-1)/(l\pi)^2\) give
\[
 A_{jk}=-\frac2{\pi^2}\left((j-k)^{-2}+(j+k)^{-2}\right)
\]
when \(j\) and \(k\) have opposite parity, and zero otherwise. The omitted \(j=0\) term is always nonnegative.

Suppose \(k\ge2\). In the sum (1) over \(j\ge1\), divide each summand by the common positive factor \(4/\pi^4\). Pair \(j=k-l\) and \(j=k+l\) for odd \(1\le l<k\). With \(C_\pm=l^{-2}+(2k\pm l)^{-2}\), their combined contribution is at least
\[
 \frac{C_-^2}{l(2k-l)}-\frac{C_+^2}{l(2k+l)}
 \ \ge\ \frac1{l^5}\left(\frac1{2k-l}-\frac1{2k+l}\right)
 =\frac2{l^4(4k^2-l^2)}>0.
\]
In particular \(l=1\) gives more than \(1/(2k^2)\). All unpaired negative terms have \(j=k+l\) with \(l\ge k\). Since \(C_+\le2/l^2\) and \(l(2k+l)\ge l^2\), their absolute total is at most
\[
 4\sum_{l=k}^\infty l^{-6}
 \le 4k^{-6}+\tfrac45 k^{-5}
 <\tfrac1{2k^2}.
\]
For the strict last inequality, multiplying the left side by \(2k^2\) gives at most \(8/2^4+8/(5\cdot2^3)=7/10\). This covers all \(k\ge2\), including the smallest one.

For \(k=1\), \(A_{01}=-2\sqrt2/\pi^2\) and \(A_{11}=1/2\). Parseval gives \(\sum_{j\ne1}|A_{j1}|^2=\|(x-1/2)e_1\|_2^2\le1/4\). As \(j^2-1\ge3\) for \(j\ge2\), the bracket in (1) is at least
\[
 \frac43\,\frac8{\pi^4}-\frac1{12}>0.
\]
Hence \(\gamma_{k+1}''(0)>0\) for every \(k\ge1\). By analyticity, for each finite \(M\) all branches \(\gamma_2,\ldots,\gamma_M\) are strictly convex throughout one common open interval around zero.

## 2. Transfer to one convex domain

Use the two successive limits of the second-eigenvalue proof; both are min–max statements for each fixed index. For clarity, on a thin trapezoid \(0<x<1,\ 0<y<\varepsilon(1+\eta x)\), use Robin parameter \(\varepsilon b/\eta\). At fixed \(b,\eta>0\), as \(\varepsilon\downarrow0\) the eigenvalues tend to those of the weighted Neumann interval form with kinetic energy \(\int(1+\eta x)|f'|^2\), boundary potential \((2b/\eta)\int|f|^2\), and denominator \(\int(1+\eta x)|f|^2\). The vertical-end term vanishes in this limit. Subtracting the affine term \(2b/\eta\) gives the potential \(-2b\int x|f|^2\) exactly, so as \(\eta\downarrow0\) the shifted eigenvalues tend to \(\gamma_j(b)\). The thin convergence follows from the transverse \(\varepsilon^{-2}\)-energy bound, fixed-domain trace compactness and min–max; the latter convergence is uniform form convergence after adding a fixed coercive constant.

Choose one \(s_0>0\) so that all \(b_i=s_0a_i\) lie in the common strict convexity interval. The minimum of the \(M-1\) strict three-point gaps in that interval is positive. Choose a single sufficiently small \(\eta>0\) to preserve them in the second limit above, then a single sufficiently small \(\varepsilon>0\) for the thin limit at all three \(b_i\)'s and all \(j\le M\). Adding back the affine term does not change any gap.

For \(d>2\), before the last choice of \(\varepsilon\), choose a small fixed factor length \(\ell\) so \(\pi^2/\ell^2\) exceeds a common upper bound for the planar gap \(\lambda_M-\lambda_1\) at the three parameters as \(\varepsilon\to0\). The \((d-2)\) interval factors then add only \((d-2)\lambda_1((0,\ell);\varepsilon b_i/\eta)\) to each of the first \(M\) planar eigenvalues: all product states with an excited interval factor lie strictly above them. This added term tends to zero at each of the three parameters, so the same finitely many strict inequalities hold for the product at sufficiently small \(\varepsilon\).

Scale the resulting body by \(\varepsilon s_0/\eta\), using \(\lambda_j(s\Omega;\alpha)=s^{-2}\lambda_j(\Omega;s\alpha)\), to put the violations at the prescribed \(a_i\)'s. Finally, smooth the support function by approximate-identity rotation averages and add a vanishing ball to give positive curvature. For every fixed eigenvalue and positive Robin parameter, Hausdorff convergence of full-dimensional convex bodies preserves the eigenvalue as proved by the radial pullback and min–max argument in the main second-eigenvalue note. All \(M-1\) gaps survive the same sufficiently small smoothing.

The excited-branch pairing in §1 is the extra mechanism beyond the second-eigenvalue theorem. The first eigenvalue's usual concavity is unchanged.