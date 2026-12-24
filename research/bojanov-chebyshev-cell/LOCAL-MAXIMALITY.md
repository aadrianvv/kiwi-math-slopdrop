# The Chebyshev polynomial is still a strict local maximizer

Research companion to [the cell counterexamples](PROOF.md). This result explains why an infinitesimal perturbation at the Chebyshev polynomial cannot produce those counterexamples.

Let \(n\ge3\), let \(x_j=\cos(j\pi/n)\) for \(0\le j\le n\), and take an interior cell \([x_{\ell+1},x_\ell]\) with \(1\le\ell\le n-2\). For any real \(p>1\), the two polynomials \(\pm T_n\) are strict local maximizers of
\[
  I(P)=\int_{x_{\ell+1}}^{x_\ell}|P'(x)|^p\,dx
\]
even in the larger interpolation box of real polynomials of degree at most \(n\) satisfying \(|P(x_j)|\le1\) at all nodes. No global maximum is asserted.

Indeed, let \(L_j\) be the Lagrange cardinal polynomial at \(x_j\), let \(c_j=2\) for the two extreme nodes and \(c_j=1\) otherwise. Evaluating the derivative of \((1-x^2)T_n'(x)\) at its simple roots, using the Chebyshev differential equation at interior roots, yields
\[
 (-1)^jL_j(\cos\theta)=-\frac{\sin(n\theta)}{nc_j}
                     \frac{\sin\theta}{\cos\theta-x_j}.
\]
Write \(s=\sin\theta\), \(f=\sin(n\theta)\) and \(F=\sin\theta/(\cos\theta-x_j)\). After substituting \(x=\cos\theta\), the directional derivative of \(I\) at \(T_n\) in direction \((-1)^jL_j\) is
\[
 \frac{p n^{p-2}}{c_j}
 \int_{\ell\pi/n}^{(\ell+1)\pi/n}
     |f|^{p-2} f(F f)'s^{1-p}\,d\theta.
\]
Use \((|f|^p)'=p|f|^{p-2} f f'\) to integrate by parts. The term \(F|f|^p s^{1-p}\) vanishes at both ends, even if \(x_j\) is a cell endpoint, because there \(F=O(|\theta-j\pi/n|^{-1})\) and \(p>1\). The derivative is consequently
\[
 \frac{(p-1)n^{p-2}}{c_j}
 \int_{\ell\pi/n}^{(\ell+1)\pi/n}
     |f|^p\,s^{-p}\,
     \frac{1+\cos^2\theta-2x_j\cos\theta}
          {(\cos\theta-x_j)^2}\,d\theta>0.
\]
The integrals at a pole are finite by \(p>1\), and the numerator is \((\cos\theta-x_j)^2+1-x_j^2\), positive in the open cell.

The interpolation coordinates \(q_j=(-1)^jP(x_j)\) identify the box with \([-1,1]^{n+1}\) and put \(T_n\) at the vertex \((1,\ldots,1)\). Each partial derivative is strictly positive there. Differentiability implies strictly smaller values at sufficiently close distinct box points: if \(u_j=1-q_j\ge0\), the linear decrease is at least the minimum partial derivative times \(\sum_j u_j\), while the remainder is \(o(\sum_j u_j)\). Symmetry gives the claim for \(-T_n\).

This is a local statement about the same comparison posed by [Bojanov, Problem 2](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2010/files_CTF-2010/Open_problems.pdf#page=8). It does not use or change the full-interval derivative inequalities. The proof uses the standard Chebyshev cardinal formula; we do not claim the formula as new.
