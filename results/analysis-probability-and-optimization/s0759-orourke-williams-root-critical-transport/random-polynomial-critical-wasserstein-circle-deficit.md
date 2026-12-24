# Logarithmic radial defect for iid roots uniform on the unit circle

Companion to the planar-density root–critical Wasserstein theorem, 17 December 2026. Same research package. The conclusion concerns exactly the pushforwards under the radius map, and in the full complex plane only furnishes a lower bound; no matching angular transport upper bound is claimed.

Let \(X_1,\ldots,X_n\) be iid Haar points of the unit circle, \(P_n(z)=\prod_i(z-X_i)\), \(Y_1,\ldots,Y_{n-1}\) its critical points, and \(\mu_n,\nu_n\) the empirical root and critical probability measures. With \(R(z)=|z|\) and \(G(z)=\sum_{k\ge0} g_k z^k\), where \(g_k\) are independent standard complex normals (\(\mathbb E|g_k|^2=1\)), define
\[
 {\cal D}=-\int_0^1\frac1{2\pi}\int_0^{2\pi}
          \log|G(r e^{it})|\,dt\,dr .
\tag{1}
\]
This is finite almost surely. The exact radial limit, in distribution, is
\[
 (n-1)\,W_1(R_\#\mu_n,R_\#\nu_n)-\frac12\log n
 \ \Longrightarrow\ {\cal D}.
\tag{2}
\]
Consequently \(\frac{n}{\log n} W_1(\mu_n,\nu_n)\ge\frac12-o_{\mathbb P}(1)\). This excludes degree-free \(O(1/n)\) for this singular radial law, in contrast to the planar-density companion.

## 1. Exact product and Jensen correction

All source points have radius one and all critical radii \(r_j=|Y_j|\) lie in the closed unit disk, by Gauss–Lucas. In fact they lie strictly inside almost surely: the roots are distinct almost surely, so a boundary critical point on the unit circle would have to equal a vertex in the unit-circle convex hull, but no simple root is also a critical point. Thus
\[
 (n-1) W_1(R_\#\mu_n,R_\#\nu_n)=\sum_{j=1}^{n-1}(1-r_j).
\]
Define the analytic process
\[
 H_n(z)=n^{-1/2}\sum_{i=1}^n\frac1{X_i-z}
      =\sum_{k\ge0}\Bigl(n^{-1/2}\sum_i\overline{X_i}^{\,k+1}\Bigr)z^k,\qquad |z|<1.
\]
Its zeros are exactly the critical points in the disk, since \(H_n=-n^{-1/2}P_n'/P_n\). Conditional on \(n-1\) phases, the last has no atoms, and hence \(H_n(0)\ne0\) almost surely. Comparing constant and leading coefficients of \(P_n'\), and using \(|P_n(0)|=1\), gives
\[
 \prod_j r_j=|P_n'(0)|/n=|H_n(0)|/\sqrt n.
\tag{3}
\]

Write \(J_n(r)=(2\pi)^{-1}\int\log|H_n(re^{it})|dt\). Ordinary Jensen on the disk of radius \(r<1\) gives
\[
 J_n(r)-\log|H_n(0)|=\sum_{r_j<r}\log(r/r_j)\ \ge0.
\]
This holds at least almost every \(r\), which is enough here. Integrating term by term over \(r\in(0,1)\), a critical radius \(s>0\) contributes \(-\log s-(1-s)\). Using (3) cancels \(\log|H_n(0)|\) exactly:
\[
 \sum_j(1-r_j)-\tfrac12\log n=-\int_0^1 J_n(r)\,dr.
\tag{4}
\]
Thus the full radial statistic is a weighted Jensen correction over all radii, not a maximum or a statement about the innermost finitely many zeros.

## 2. Local analytic limit and boundary control

Pemantle–Rivin, [*The distribution of zeros of the derivative of a random polynomial*](https://www2.math.upenn.edu/~pemantle/papers/zeros.pdf), 2013, prove the interior Gaussian analytic zero-process limit for this model. For the needed analytic form, the first \(K\) coefficients of \(H_n\) converge jointly to the first \(K\) independent standard complex normals, by the multivariate CLT: distinct positive powers of a Haar circle point have orthogonal Hermitian covariances and zero pseudo-covariances. Each coefficient has second moment one uniformly in \(n\). On \(|z|\le r<1\) the expected sup norm of the series tail after order \(K-1\) is bounded by \(r^K/(1-r)\) by summing the expected absolute coefficients. The same bound holds for \(G\). This yields local-uniform analytic convergence in distribution \(H_n\Rightarrow G\) on the disk.

For fixed \(u<1\), the functional \(h\mapsto\int_0^u(2\pi)^{-1}\int\log|h(re^{it})|dt\,dr\) is continuous at every analytic \(h\) on the disk with \(h(0)\ne0\), in the local-uniform topology. Indeed Jensen writes it as \(u\log|h(0)|\) plus a sum over zeros with \(|\zeta|\le u\) of \(u\log(u/|\zeta|)-u+|\zeta|\), taking the contribution as zero outside radius \(u\). The weight is continuous at \(u\) and there is no zero near zero. Rouché on a slightly larger circle avoiding zeros gives continuous convergence of these finitely many zeros as a multiset, including when a limit zero lies exactly at \(u\). By the continuous mapping theorem this proves convergence for the cut-off integrals.

The moving boundary tail does not require control of the individual near-unit critical radii. For every \(r<1\), orthogonality of the coefficients gives \(\mathbb E|H_n(re^{it})|^2=(1-r^2)^{-1}\), also true for \(G\). The bound \(\log_+ x\le\tfrac12\log(1+x^2)\) and Jensen (concavity) give
\[
 \mathbb E\int_{1-\varepsilon}^1\frac1{2\pi}\int
 \log_+|H_n(re^{it})|dt\,dr
 \le C\varepsilon(1+|\log\varepsilon|),
\]
uniformly in \(n\) and for \(G\) as well. The negative part of the angular mean \(J_n(r)\) is at most \(\log_-|H_n(0)|\) by the nonnegative Jensen sum, and these random variables are tight as \(n\to\infty\) by the nondegenerate Gaussian limit at zero. For \(G\) the same negative bound holds with \(\log_-|g_0|<\infty\) almost surely. Hence the cut-off boundary means vanish in probability uniformly as \(\varepsilon\downarrow0\), and the integral for \(G\) is finite almost surely. Passing to the limit in (4) proves (2). Equivalently
\[
 {\cal D}=-\log|g_0|-\sum_{\zeta:G(\zeta)=0}\bigl[-\log|\zeta|-(1-|\zeta|)\bigr]
\]
with a nonnegative, almost surely finite correction sum. The limit is not constant: it is at most \(-\log|g_0|\), which is unbounded below with positive tail at each threshold, whereas the limit is finite almost surely.

## 3. Scope and earlier work

Pemantle–Rivin's local interior process convergence and Subramanian [ECP 2012](https://arxiv.org/abs/1207.0125) on empirical convergence for circular root laws are credited. The new step here is the exact radial deficit identity together with uniform integrability of the positive angular log near the growing boundary, giving a centered law for the entire near-boundary population. No exact radial deficit law was located in the initial literature pass. The projection \(z\mapsto|z|\) is 1-Lipschitz, so the planar Wasserstein lower bound follows without any claim that angular motion is negligible or of matching order.