# A logarithmic root–critical transport obstruction for bounded planar densities with a hole

Companion to the log-free random-polynomial transport result under finite simple Cauchy zeros, 17 December 2026. Same package; proof and exact priority pending independent checks. This is a lower bound on transport, not a full Wasserstein asymptotic.

Let \(\mu\) be rotationally invariant, supported on the closed unit disk, with bounded planar density. Suppose its inner empty radius \(a:=\sup\{r:\mu(B(0,r))=0\}\) satisfies \(0<a<1\). Let \(X_i\) be iid \(\mu\), \(P_n(z)=\prod_{i=1}^n(z-X_i)\), and \(Y_j\) its \(n-1\) critical points, counted with multiplicities. Then in probability
\[
 \frac{\sum_i|X_i|-\sum_j|Y_j|}{\log n}\longrightarrow \frac a2.
\tag{1}
\]
In particular if \(\mu_n,\nu_n\) are the root and critical empirical probability measures,
\[
  W_1(\mu_n,\nu_n)\ge \bigl(a/2-o_{\mathbb P}(1)\bigr)\frac{\log n}{n}.
\tag{2}
\]
The same lower bound holds for Wasserstein distance of the radial pushforwards. For instance (2) holds for uniform area measure on every concentric annulus of inner radius \(a\). This example has bounded area density, unlike the uniform-circle radial-deficit theorem. It cannot be included in the finite-simple-Cauchy-zero theorem: its Cauchy transform vanishes on the entire hole. Rescaling shows the coefficient in (1) is the physical inner radius divided by two for any bounded radial support.

## 1. An exact integrated Jensen identity

Write \(L_n=P_n'/P_n\) and \(J_n(r)=(2\pi)^{-1}\int_0^{2\pi}\log|L_n(r e^{it})|\,dt\). Roots are simple almost surely by absolute continuity, all roots and criticals lie strictly inside the unit disk (Gauss–Lucas), and \(L_n(0)\ne0\) almost surely by conditioning on the last root, whose reciprocal has a density. Jensen applied to \(P_n'\) and \(P_n\), then subtracted, gives
\[
 J_n(r)=\log|L_n(0)|+\sum_{|Y_j|<r}\log\frac{r}{|Y_j|}
                    -\sum_{|X_i|<r}\log\frac{r}{|X_i|}.
\]
Mean logs on the unit circle are determined by the leading coefficients, so \(J_n(1)=\log n\). Integrate using \(\int_s^1\log(r/s)dr=-\log s-(1-s)\), obtaining the exact identity
\[
 \sum_i |X_i|-\sum_j |Y_j|=1+\log n-\int_0^1 J_n(r)\,dr.
\tag{3}
\]
All angular logs are integrable, including any isolated logarithmic singularity on an intermediate circle; the finitely many exceptional radii can alternatively be excluded from the radial integral.

## 2. On the hole the scale is \(\sqrt n\)

The radial Cauchy transform is \(m(z)=F(|z|)/z\) for \(z\ne0\), where \(F(r)=\mu(B(0,r))\), and \(m(0)=0\). This follows by averaging \(1/(z-r e^{it})\) in \(t\). Thus \(m=0\) on the hole. The analytic function \(H_n=L_n/\sqrt n\) on \(|z|<a\) has second moment
\[
 \mathbb E|H_n(z)|^2
 =\int |z-w|^{-2}d\mu(w)
 \le C\log(e/(a-|z|)).
\]
The equality uses independence and zero mean there. The bound follows by integrating the two-dimensional kernel with bounded density, lower cutoff \(a-|z|\), and maximum distance at most two. It follows that the expected integral over \(0<r<a\) of the angular mean positive log of \(|H_n|\) is bounded uniformly in \(n\), using \(\log_+ x\le\frac12\log(1+x^2)\) and concavity. The negative part of its angular mean is bounded by \(\log_-|H_n(0)|\) by Jensen on the hole; this last sequence is tight by the nondegenerate complex CLT for the mean-zero bounded rotational variables \(1/(-X_i)\). Therefore
\[
 \int_0^a J_n(r)\,dr=\tfrac a2\log n+O_{\mathbb P}(1).
\tag{4}
\]
In particular the near-inner-rim piece of the hole is included in the estimate, not thrown away using only compact-subdisk convergence.

## 3. Outside the hole the scale is \(n\), including negative logs near the rim

Put \(T_n(z)=L_n(z)/n\). Uniformly in \(|z|\le1\), \(V_z=1/(z-X_1)\) has a density bounded by an absolute-for-\(\mu\) constant. In fact its planar density at \(v\ne0\) is \(\rho_\mu(z-1/v)|v|^{-4}\), and its support has \(|v|\ge1/2\). By convolution and rescaling the density of \(T_n(z)\) is at most \(C n^2\) uniformly. In particular, for any event \(E\) of probability \(p\), for each fixed \(z\) we have
\[
 \mathbb E[\log_-|T_n(z)|\,{\bf 1}_E]
 \le\int_0^\infty\min(p,C n^2 e^{-2t})\,dt
 \le C p(1+\log n+|\log p|).
\tag{5}
\]
At \(p=0\) the bound is zero. Also \(\sup_z \mathbb E|T_n(z)|\le C\), by the bounded density and local integrability of \(1/|z-w|\). Thus the expected positive log is uniformly bounded. Taking \(p=1\) in (5), the radial strip \(a<r<a+u\) contributes \(O(u\log n)\) to the expected absolute angular log of \(T_n\), uniformly for all \(n\ge2\).

Fix \(u>0\). On \(a+u\le |z|\le1\), \(|m(z)|\ge F(a+u)>0\). Uniformly for \(|z|\le1\), truncating \(V_z\) above modulus \(n\) changes the mean by \(O(n^{-1})\), the probability any of the \(n\) summands is truncated is \(O(n^{-1})\), and the truncated second moment is \(O(\log n)\). Indeed for large \(t\), \(\Pr(|V_z|>t)\le C t^{-2}\) by the disk around \(z\) of radius \(1/t\); all three bounds follow by integration. Chebyshev on the truncated mean then gives \(\Pr(|T_n-m|>|m|/2)=O_u((\log n)/n)\). On its complement \(\log_-|T_n|\le\log_-(|m|/2)\); on the exceptional event (5) gives \(o_u(1)\). Thus the integral from \(a+u\) to \(1\) of the expected absolute angular log of \(T_n\) is \(O_u(1)\). Combining with the strip bound, divide the full outer integral by \(\log n\), use Markov, and then let \(u\downarrow0\); this proves
\[
 \int_a^1 J_n(r)\,dr=(1-a)\log n+o_{\mathbb P}(\log n).
\tag{6}
\]
For the uniform annulus alone the remainder can be made \(O_{\mathbb P}(1)\): here \(F(r)=(r^2-a^2)/(1-a^2)\), so use \(u=n^{-1/4}\), \(|m|\gtrsim u\), and the exceptional probability becomes \(O(n^{-1/2}\log n)\); on good events \(\log_-(|m|/2)\lesssim 1+|\log(r-a)|\) integrable uniformly. The strip of width \(u\) contributes \(o(1)\) in the same expected absolute bound. No sharper centered law is needed here.

Equations (3), (4), and (6) prove (1). Normalizing replaces \(\sum|X_i|-\sum|Y_j|\) by \(n\int |z|\,d(\mu_n-\nu_n)=\sum|X_i|-\sum|Y_j|-\frac1{n-1}\sum|Y_j|\), changing it by at most one. Testing the 1-Lipschitz function \(|z|\) proves (2).

## 4. Prior distinction

The inverse-Cauchy-transform displacement heuristic and bounded-density logarithmic upper under an additional small-ball hypothesis are from O'Rourke–Williams [EJP 2020](https://arxiv.org/abs/1810.06781), especially Theorems 2.3, 2.8 and §5. For the uniform annulus their small-ball hypothesis does not hold: \(F(r)\asymp r-a\) near \(a\), so \(\Pr(|m(X)|<\varepsilon)\asymp\varepsilon\), rather than exponent two or \(1+\delta\). This consequence does not contradict their theorem; it shows that degree-free \(O(1/n)\) cannot hold for all bounded planar densities. The literature search did not locate the inner-hole coefficient (1) in earlier results. The singular circle result has a different hypothesis and a different exact radial statistic.