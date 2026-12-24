# The almost-sure boundary-area law can fail without corners: an exact log–log threshold

**Same package** as the [all-body planar boundary-turning law](reitzner-planar-boundary-polygons-turning-measure-fluctuations.md), and distinct from its [distributional curvature-cusp transition](reitzner-planar-boundary-polygons-curvature-cusp-transition.md). [Reitzner (2003)](https://doi.org/10.1214/aop/1068646381) gives a strong law for boundary-sampled volume in the smooth positive-curvature class; see also [Schneider’s handbook discussion](https://home.mathematik.uni-freiburg.de/rschnei/DCG.Chapter13.pdf#page=10). Here we identify an exact almost-sure failure threshold in a family of strictly convex \(C^1\) curves with one diffuse curvature cusp. No claim concerns independent sample rows or arbitrary interior-sampled polygons.

Take the first \(n\) sites of one i.i.d. infinite sample on a convex planar boundary, with positive continuous arclength density \(\rho\). In the unit sampling clock \(t\in\mathbb T\), the weighted turning measure \(\nu\) from the companion has density \(g(t)=\kappa(s(t))/\rho(s(t))^3\); assume the arclength curvature is absolutely continuous. Suppose \(g\) is bounded off each neighborhood of \(0\) and for some \(\gamma,c>0\),
\[
 m(r):=\int_{|t|<r}g(t)\,dt\sim \frac{c}{[\log\log(1/r)]^\gamma},\qquad
 0\le g(t)\le\frac{C}{|t|\log(1/|t|)[\log\log(1/|t|)]^{\gamma+1}}
 \quad(0<|t|\ll1). \tag{1}
\]
Put \(M=\tfrac12\int_{\mathbb T}g\), and let \(D_n\) denote missed area. Then \(n^2D_n\to M\) in probability, but almost surely
\[
 \liminf_n n^2D_n=M,\qquad
 \begin{cases}
  \displaystyle\limsup_n\frac{n^2D_n-M}{(\log\log n)^{2-\gamma}}=\frac c8,&0<\gamma\le2,\\[6pt]
  n^2D_n\longrightarrow M,&\gamma>2 .
 \end{cases} \tag{2}
\]
In particular the unscaled limsup is infinite for \(0<\gamma<2\), and is \(M+c/8\) at \(\gamma=2\). The conclusions also hold for the chronological Poisson process of rate one, with time in place of \(n\).

## 1. The nested two-sided gap envelope

Let \(L_n(t),R_n(t)\) be the two directed clock distances from \(t\) to the nearest sample, and \(Y_n(t)=n^2L_n(t)R_n(t)\). At the fixed point \(0\),
\[
             \limsup_n \frac{Y_n(0)}{(\log\log n)^2}=\frac14
             \quad\text{a.s.} \tag{3}
\]
Indeed the tail of \(n(L_n(0)+R_n(0))\) at \(u\le n\) is
\((1-u/n)^{n-1}(1+(n-1)u/n)\), obtained by integrating the joint void law \(\mathbb P(L_n(0)>a,R_n(0)>b)=(1-a-b)^n\). On any geometric grid \(n_j=\lfloor q^j\rfloor\) with \(q>1\), exceeding \((1+\epsilon)\log\log n_j\) is summable. Monotonicity of both gaps in the nested sample extends the upper bound between grid points at cost at most \(q(1+o(1))\); let \(q\downarrow1,\epsilon\downarrow0\) over countable choices. The upper half of (3) follows by the arithmetic–geometric mean inequality. For the lower bound choose \(b>1\) with \(b(1-\epsilon)<1\) and \(n_j=\lfloor\exp(j^b)\rfloor\). Require that the new sites with labels \(n_{j-1}+1,\dots,n_j\) avoid the arc of radius \(a_j=(1-\epsilon)\log\log n_j/(2n_j)\) about zero. These events are independent with probabilities asymptotic to \(j^{-b(1-\epsilon)}\), so occur infinitely often. The probability of any older site in that arc is at most \(2a_j n_{j-1}\), summable. On the resulting subsequence both gaps are at least \(a_j\). Let \(\epsilon\downarrow0\).

We also use
\[
 \sup_{|t|\le(\log n)/n}\{L_n(t)+R_n(t)\}
                              = O((\log\log n)/n)\quad\text{a.s.} \tag{4}
\]
On a geometric grid, an overly long gap on this small region contains an empty subinterval on a deterministic mesh of size comparable to \(\log\log n/n\), with at most \(O(\log n)\) subintervals tested (include the two strips just outside the region). Each has empty probability at most \((\log n)^{-C'}\) for the desired large gap constant; the union bound is summable on the grid. Gap monotonicity and decreasing region radius extend the estimate to intervening \(n\).

## 2. Three spatial scales and the sharp threshold

In the linear representation of the companion, \(n^2J_n=\tfrac12\int Y_n(t)g(t)dt\). Under its cornerless hypotheses the exact area identity gives \(D_n/J_n\to1\) almost surely (when \(J_n>0\)): the maximum sample gap tends to zero, the largest turning mass in any such gap tends uniformly to zero, and hence sine of the turn equals the turn up to a uniformly vanishing relative error. The continuous positive clock derivative similarly replaces arclength gap products by \(w(t)^2L_nR_n\) with a uniformly vanishing relative error. This uses the positive uncentered linearization, not a centered second-moment bound.

Fix \(a>1\), and split at \(r_n=n^{-a}\) and \(R_n=(\log n)/n\). Write \(V_n=\log\log n\). Eventually there is no sample in \(|t|<r_n\) almost surely: \(\sum_k\mathbb P(|U_k|<k^{-a})<\infty\), and the finitely many exceptional old samples are at positive distance from zero. On that interval the two nearest endpoints are fixed, and \(|Y_n(t)-Y_n(0)|\le C n^2 |t|(L_n(0)+R_n(0)+|t|)=o(1)\) by (4). The inner score is consequently \(\frac12m(r_n)Y_n(0)+o(1)\). On the annulus \(r_n\le|t|\le R_n\), (1) gives mass \(O(V_n^{-\gamma-1})\), since the two \(\log\log(1/r)\) differ by \(O(1)\). By (4) its score is \(O(V_n^{1-\gamma})\).

The outer score tends almost surely to \(M\). To see it first on a geometric grid \(n_j\), its mean tends to \(M\) by the exact pointwise gap mean \(n^2/((n+1)(n+2))\). The uniform covariance bound in §3 of the companion gives
\[
 \operatorname{Var}\!\left(\int Y_n g\,{\bf1}_{|t|>R_n}\right)
   \le C n^{-1}\|g{\bf1}_{|t|>R_n}\|_2^2
   \le \frac{C}{(\log n)^3(\log\log n)^{2\gamma+2}} .
\]
For the last bound integrate (1) squared after the substitution \(u=\log(1/|t|)\), whose exponential integral is controlled by its upper endpoint. The bounds still hold if the two consecutive geometric grid indices are interchanged in the cutoff and the sample size. Chebyshev and Borel–Cantelli therefore apply to the two crossed grid sequences as well. If \(n_j\le n\le n_{j+1}\) then the unnormalized outer integrals are bounded below by the \(n_{j+1}\)-sample integral over \(|t|>R_{n_j}\), and above by the \(n_j\)-sample integral over \(|t|>R_{n_{j+1}}\). Multiplying by \(n^2\) costs at most the factors \(q^{\pm2}\); let \(q\downarrow1\) on countably many grids.

Since \(m(r_n)=cV_n^{-\gamma}(1+o(1))\), (3) and these three scales give
\[
             n^2J_n=M+\frac c2 V_n^{-\gamma}Y_n(0)
                           +o(1+V_n^{2-\gamma})\quad\text{a.s.}
\]
The relative area approximation transfers this expansion to \(n^2D_n\), which has at most order \(1+V_n^{2-\gamma}\). For the liminf, use the outer contribution directly and positivity to get at least \(M\) even when the displayed error scale diverges. The distributional first law from the companion yields a deterministic subsequence converging a.s. to \(M\). Equation (3) now proves (2). In the chronological Poisson model condition on the common i.i.d. spatial list; independent arrival times satisfy \(N(t)/t\to1\) and visit every integer, preserving all the displayed limits.

Finally these examples exist with uniform arclength and a single cusp: take the symmetric nonnegative local density equal near zero to the derivative in \(r\) of \((c/2)[\log\log(1/r)]^{-\gamma}\), smooth it off zero, and use the small-amplitude closure adjustment with sine and cosine given in the [power-cusp companion, §3](reitzner-planar-boundary-polygons-curvature-cusp-transition.md). That adjustment has bounded curvature and does not change the cusp exponent or the leading mass coefficient of the selected perturbation. The resulting tangent is continuous and strictly turns, and the boundary is strictly convex, smooth except at the cusp.
