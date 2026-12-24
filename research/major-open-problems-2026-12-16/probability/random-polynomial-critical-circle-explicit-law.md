# The circle radial deficit: independent series and exact variance

17 December 2026. A short optional corollary to *Logarithmic radial defect for iid roots uniform on the unit circle*. This identifies the law of the Gaussian-analytic-function limit already obtained there, without claiming convergence of expectations or variances of the finite-\(n\) polynomial statistics, or a planar transport upper bound.

Let the \(U_k\) be independent uniform random variables on \([0,1]\), and let \(\gamma_{\rm E}\) denote Euler's constant. With \({\cal D}\) the limiting variable of the original circle statement, one has
\[
 {\cal D}\ \overset{d}{=}\ \frac{\gamma_{\rm E}}2+\log2-1+
   \sum_{k=1}^\infty\left[(1-U_k^{1/(2k)})-\frac1{2k+1}\right].       \tag{1}
\]
The series is centered and converges in \(L^2\) and almost surely. In particular
\[
 \mathbb E{\cal D}=\frac{\gamma_{\rm E}}2+\log2-1,\qquad
 \operatorname{Var}({\cal D})=2\log2-\frac{\pi^2}{8}.
\]

## 1. Replace the constant coefficient by a boundary mean

For the disk Gaussian analytic function \(G(z)=\sum_{k\ge0}g_k z^k\) with standard complex normal coefficients, let \(s\) range over the moduli of its zeros, counting multiplicities, and \(J(r)\) be the angular mean of \(\log|G|\) at radius \(r\). Put \(q(s)=-\log s-(1-s)\). The integrated Jensen identity in the circle draft gives
\[
 {\cal D}=-\log|g_0|-\sum_s q(s),\qquad \sum_s q(s)<\infty
 \quad\hbox{almost surely}.                                     \tag{2}
\]

The normalized mean \(J(r)+\tfrac12\log(1-r^2)\) tends to \(-\gamma_{\rm E}/2\) in \(L^2\) as \(r\uparrow1\). To see this, the pointwise normalized field \(Z_r(t)=\sqrt{1-r^2}G(re^{it})\) is standard proper complex normal, and its correlation at angular separation \(t\) is \(\rho_r(t)=(1-r^2)/(1-r^2e^{it})\) up to conjugating \(t\). For standard proper complex normals with correlation \(\rho\), the covariance of their log moduli is bounded in absolute value by \(C|\rho|^2\). Indeed after a phase rotation one may write the second variable as \(|\rho|\) times the first plus an independent normal of coefficient \(\sqrt{1-|\rho|^2}\). In the bivariate-real orthonormal Hermite basis, the transition multiplies total-degree-\(j\) components by \(|\rho|^j\) (the Gaussian Hermite generating formula). The centered log modulus has no degree zero or one component by centering and evenness, and belongs to \(L^2\) because the squared modulus is exponential. This proves the covariance bound. The variance of the angular mean is therefore at most a constant times
\[
 \int_0^{2\pi}|\rho_r(t)|^2\frac{dt}{2\pi}
   =\frac{(1-r^2)^2}{1-r^4}\ \longrightarrow 0 .
\]
Its expectation is \(\mathbb E\log|g_0|=-\gamma_{\rm E}/2\).

Write \(S(r)=\sum_{s<r}(1-s)\) and \(N(r)=\#\{s<r\}\). Ordinary Jensen gives \(J(r)=\log|g_0|+\sum_{s<r}\log(r/s)\). For these zeros,
\(\log(r/s)-q(s)=\log r+1-s\), so (2) gives
\[
 {\cal D}=S(r)+N(r)\log r+\tfrac12\log(1-r^2)
       -\bigl[J(r)+\tfrac12\log(1-r^2)\bigr]-\sum_{s\ge r}q(s).
                                                                    \tag{3}
\]
The last tail tends to zero almost surely.

## 2. Independent moduli and the compensated series

By [Peres–Virág, Theorem 2(ii)](https://arxiv.org/pdf/math/0310297#page=3), the *joint unordered multiset* of moduli of the GAF zeros has the same law as \(\{R_k:k\ge1\}\) with \(R_k=U_k^{1/(2k)}\) independent as above. This joint multiset result, not merely the one-disk counting law, applies to every \(S(r)\) in (3). There is no need to couple the \(U_k\) independently of \(g_0\); the term depending on it was already replaced by the Gaussian boundary-mean limit. In particular \(N(r)\) has the law of a sum of independent Bernoulli variables of means \(r^{2k}\). Thus \(\mathbb E N(r)=r^2/(1-r^2)\) and \(\operatorname{Var}N(r)\le\mathbb E N(r)\); multiplying by \(\log r\) gives \(N(r)\log r\to-1/2\) in \(L^2\).

For the independent model, \(S(r)=\sum_k(1-R_k)\mathbf1_{\{R_k<r\}}\) in distribution (only finitely many terms are nonzero almost surely for any \(r<1\)). Since
\[
 \mathbb E(1-R_k)^2=\frac{1}{(2k+1)(k+1)},
\]
independence and dominated convergence for the sums of variances show
\[
 S(r)-\mathbb E S(r)\ \Longrightarrow\
     \sum_{k\ge1}\left[(1-R_k)-\frac1{2k+1}\right].
\]
This is \(L^2\) convergence under the independent representation: the variance of the centered difference is the sum of the variances of the omitted tails \((1-R_k)\mathbf 1_{\{R_k\ge r\}}\), dominated by the displayed summable moments. The limiting series also converges almost surely as an independent centered sum with finite total variance. Integrating a single term against density \(2k t^{2k-1}\) yields
\[
 \mathbb E S(r)=(1-r)\sum_{k\ge1}r^{2k}+
                 \sum_{k\ge1}\frac{r^{2k+1}}{2k+1}
       =\frac{r^2}{1+r}+\operatorname{arctanh}r-r.
\]
Consequently \(\mathbb E S(r)+\tfrac12\log(1-r^2)\to\log2-\tfrac12\). Combine this with (3), the boundary mean and \(N(r)\log r\) to get (1).

Finally the variance of the centered series is the sum of
\(-1/(k+1)+2/(2k+1)-1/(2k+1)^2\). The first two terms jointly sum to \(2\log2-1\) by harmonic sums, and the last subtracted sum is \(\pi^2/8-1\). This proves the moment statements for the limiting law alone.
