# The last singleton of the Brownian-net point set

This is a consequence of the [marked excursion law](EXCURSIONS.md), not a separate novelty claim. Start the standard branching-coalescing point set from \(\{0\}\). Let \(G\) be its last singleton time, \(Z\) its unique point at that time, and \(H\) the supremum of the widths of its completed excursions before \(G\). For \(s\ge0\), \(\theta\in\mathbb R\), \(h>0\), set \(u=s+\theta^2/4\), \(v=s+\theta^2/2\), and \(r=\sqrt{1+u}\). Then
\[
  \mathbb E[e^{-sG+i\theta Z};H<h]
   =\frac{4}{4+v+2(r-1)+4r/(e^{2rh}-1)}.
\]
At \(h=\infty\), omit the last denominator term. In particular \(H\) is exponential of rate 2,
\[
   \mathbb E e^{-sG}=\frac4{(1+\sqrt{1+s})^2},\qquad
   \mathbb E e^{i\theta Z}
      =\frac{2}{\sqrt{1+\theta^2/4}\left(1+\sqrt{1+\theta^2/4}\right)}.
\]
Thus \(\mathbb E G=1/2\) and \(\mathbb E Z^2=3/8\). The recentered final infinite excursion is independent of \((G,Z,H)\).

## Proof

In the singleton occupation clock the first infinite mark has label \(B\sim\mathrm{Exp}(4)\), independently of the finite Poisson marks and of the singleton-clock Brownian motion. Its mark is independent of its own label and of both these processes. Recover \(G=B+\sum_{\ell<B}\zeta_\ell\) and \(Z\) as in the marked excursion law. Conditionally on the gap and clocks, the center is Gaussian with bracket \(B+\tfrac12\sum_{\ell<B}\zeta_\ell\) at \(G\). This follows from the independent Brownian drivers in the sticky pair; \(H\) is determined by the gap. These two observations reduce the transform to the finite-mark Poisson functional, including a zero factor for any mark reaching \(h\).

For the finite excursions the Laplace exponent of the durations is
\[
  \int_0^\infty(1-e^{-ut})\,\frac{e^{-t}}{\sqrt\pi\,t^{3/2}}\,dt
   =2(\sqrt{1+u}-1).
\]
Differentiation under the integral gives \(1/\sqrt{1+u}\), and both sides vanish at zero. For the extra cutoff cost, let \(Y\) have generator \(\partial_x^2+2\partial_x\), and write \(T_x\) for its hitting time of \(x\). Solving the elementary two-boundary ODE gives
\[
 \mathbb E_x(e^{-uT_h};T_h<T_0)=e^{h-x}\frac{\sinh(rx)}{\sinh(rh)},
 \quad
 \mathbb E_h(e^{-uT_0};T_0<\infty)=e^{-(1+r)h}.
\]
In the occupation-time convention the excursion entrance normalization is \(2/x\) as \(x\downarrow0\), since the width-\(x\) intensity is \(4/(1-e^{-2x})\). By the strong Markov property at first hit of width \(x\) and bounded convergence on excursions reaching \(h\), the additional cutoff cost is therefore the limit of \(2/x\) times the product above, namely \(4r/(e^{2rh}-1)\). This product includes the return to zero, so it only charges completed marks. At \(B=b\) exponentiate the sum of the two costs times \(-b\), multiply by \(e^{-vb}\), then integrate against \(4e^{-4b}\,db\). The asserted formulas follow, along with independence of the recentered final mark from its past by the Poisson construction.
