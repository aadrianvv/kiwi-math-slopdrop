# Strict spectral monotonicity of Gaussian ball exponents

Research candidate, 17 December 2026. **Independently proof-checked. Literature screening is preliminary.** This proves the ball-exponent half of Remark 4 of Feldheim–Feldheim–Mukherjee. It does not settle the separate one-sided persistence-exponent half.

## 1. Statement

Let \(\rho,\nu\) be finite nonnegative symmetric spectral measures of centered real stationary Gaussian processes on \(\mathbb Z\) or \(\mathbb R\). On \(\mathbb Z\) work on the spectral torus \([-\pi,\pi)\). On \(\mathbb R\) assume the finite log-\((1+\beta)\) spectral moment condition \(\mathcal L\) of Feldheim–Feldheim–Mukherjee (some \(\beta>0\)), which ensures continuous versions. At a fixed radius \(\ell>0\), write
\[
p^\ell_\rho(T)=P\{\sup_{t\in[0,T]}|f_\rho(t)|\le \ell\},\qquad
\psi^\ell_\rho=\lim_{T\to\infty}-T^{-1}\log p^\ell_\rho(T),
\]
with only integer times included on \(\mathbb Z\). If the absolutely continuous part of \(\nu\) is nonzero, there are constants \(c>0\) and \(T_0<\infty\), depending on the measures and \(\ell\), such that
\[
p^\ell_{\rho+\nu}(T)\le e^{-cT}p^\ell_\rho(T), \qquad T\ge T_0.   \tag{1}
\]
The same conclusion holds with the strict small-ball condition \(\sup|f|<\ell\). In particular \(\psi^\ell_{\rho+\nu}>\psi^\ell_\rho\). These exponents exist and are finite in the stated class, even if \(\rho\) is zero or purely singular: the existence follows by the usual stationary Gaussian correlation/subadditivity argument as recalled by Feldheim–Feldheim–Mukherjee; finiteness follows from positive small-ball probability on a unit interval and the Gaussian correlation inequality on translated unit blocks. The proof of (1) does not assume that \(\psi^\ell_\rho>0\); their Theorem 2 says it is positive exactly when \(\rho\) has an absolutely continuous component. Their Theorem 3(I) already gives equality when \(\nu\) is purely singular. Their formulation uses a strict ball. The sandwich \(p_{<\ell}(T)\le p_{\le\ell}(T)\le p_{<\ell+\epsilon}(T)\), followed by their Theorem 4(I) continuity in radius, also transfers that equality to closed balls. Thus the equality classification in Remark 4 holds exactly for the ball part in both time settings.

## 2. A finite-dimensional strengthened Anderson inequality

Suppose \(X,Y\) are independent centered Gaussian vectors in \(\mathbb R^D\), and \(I\) is a set of \(n\) observed coordinates. Assume
\[
{\rm tr}\,\Sigma_{X,I}\le Bn,\qquad
\|\Sigma_{Y,I}\|_{\rm op}\le H,\qquad
{\rm Var}(Y_i)\ge v>0\quad(i\in I),                            \tag{2}
\]
for fixed \(B,H,v\). There is \(c>0\), depending only on \(B,H,v,\ell\), such that
\[
P\{X+Y\in K_D\}\le e^{-cn}P\{X\in K_D\},\qquad
K_D=[-\ell,\ell]^D,                                            \tag{3}
\]
for all sufficiently large \(n\), regardless of \(D\) or the remaining coordinates. Here and below a fixed upper radius \(\ell\) controls all constants uniformly for smaller positive radii.

First assume that \(X\)'s full covariance \(\Sigma\) is positive definite, and write \(\|z\|_{\Sigma^{-1}}=(z^\top\Sigma^{-1}z)^{1/2}\). For a deterministic translation \(y\), put \(A=K_D+y\) and \(A'=K_D-y\); let \(d\) be the infimum of \(\|a-a'\|_{\Sigma^{-1}}\) over these two translated cubes. Writing \(g\) for the density of \(X\), the Gaussian midpoint identity gives
\[
g((a+a')/2)=\sqrt{g(a)g(a')}\exp(\|a-a'\|_{\Sigma^{-1}}^2/8).
\]
Since \((A+A')/2=K_D\), Prékopa–Leindler applied to the two restricted densities and the density on \(K_D\) yields
\[
P(X\in K_D)\ge e^{d^2/8}\sqrt{P(X\in A)P(X\in A')}
 = e^{d^2/8}P(X+y\in K_D).                                    \tag{4}
\]
Endpoint equalities in the supports are immaterial; outside them the multiplicative Prékopa–Leindler comparison has right hand side zero. This argument uses symmetry only for the last equality.

The full Mahalanobis norm bounds the corresponding norm on any marginal: \(\|z\|_{\Sigma^{-1}}\ge\|z_I\|_{\Sigma_{X,I}^{-1}}\). This follows by restricting the supremum \(\sup_u (2u^\top z-u^\top\Sigma u)\) for its square to vectors supported on \(I\). Fix \(M>0\). Let \(S\subset\mathbb R^n\) be the spectral subspace of \(\Sigma_{X,I}\) with eigenvalues \(>M\), of dimension \(r\le Bn/M\) by (2), and denote orthogonal projection onto \(S^\perp\) by \(\Pi\). Since \(\Sigma_{X,I}^{-1}\succeq M^{-1}\Pi\), and the difference of the two unshifted cubes in the marginal is \(2K_n\), we have
\[
d\ge 2M^{-1/2}\inf_{z\in K_n}\|\Pi(y_I-z)\|
 =2M^{-1/2}{\rm dist}(y_I,K_n+S).
\]
Here \(\inf_{s\in S}\|y_I-z-s\|=\|\Pi(y_I-z)\|\). Thus (4) gives the finite-window comparison
\[
P(X+y\in K_D)\le P(X\in K_D)
  \exp[-{\rm dist}(y_I,K_n+S)^2/(2M)].                         \tag{5}
\]
There is no uniform upper or lower bound on \(\Sigma\) in this argument: the trace hypothesis discards only a small-dimensional exceptional subspace of the selected marginal.

## 3. Gaussian translations cannot hide in the exceptional subspace

Let \(Z=Y_I\). For any deterministic \(s\in\mathbb R^n\), the function \(g_s(z)={\rm dist}(z-s,K_n)\) is 1-Lipschitz and
\[
E g_s(Z)^2=\sum_{i=1}^{n}E[(|Z_i-s_i|-\ell)_+^2]
 \ge n\mu,\qquad
\mu=E[(|\sqrt v\,G|-\ell)_+^2]>0
\]
with \(G\) a standard real normal. Indeed the scalar function being averaged is even and convex; as a function of the shift its Gaussian expectation is even convex and minimized at zero. At zero its expectation increases with the Gaussian variance by the pointwise scaling representation. By the Gaussian Poincaré inequality and the operator bound in (2), \({\rm Var}(g_s(Z))\le H\), even if \(Z\) is singular (write it as a linear image of standard normals). Thus \(E g_s(Z)\ge\sqrt{n\mu-H}\). Put \(u=\sqrt\mu/8\); for large \(n\) the mean is at least \(6u\sqrt n\). Gaussian Lipschitz concentration now gives, uniformly in \(s\),
\[
P\{g_s(Z)\le 3u\sqrt n\}\le e^{-c_1n},\qquad c_1=9u^2/(2H)>0.
\]
Also \(E\|Z\|\le\sqrt{Hn}\) and the norm is 1-Lipschitz, so
\[
P\{\|Z\|>(\sqrt H+1)\sqrt n\}\le e^{-n/(2H)}.
\]

On the complementary norm event, a point \(s\in S\) with \(g_s(Z)\le u\sqrt n\) must satisfy \(\|s\|\le A_0\sqrt n\), where \(A_0=\sqrt H+1+\ell+u\), since a point of \(K_n\) has norm at most \(\ell\sqrt n\). This ball of \(S\) has a deterministic \(u\sqrt n\)-net of cardinality at most \((1+2A_0/u)^r\), by the standard volume packing comparison in its \(r\)-dimensional Euclidean geometry. Every such \(s\) then yields a net point \(s'\) with \(g_{s'}(Z)\le2u\sqrt n\). Choose \(M\) so large that \((B+1)M^{-1}\log(1+2A_0/u)<c_1/2\). The union bound and the bound on \(r\) give
\[
P\{{\rm dist}(Z,K_n+S)\le u\sqrt n\}\le e^{-c_1n/2}+e^{-n/(2H)}. \tag{6}
\]
The infimum over \(S\) is attained: \(K_n\) is compact and the minimizing \(s\) for each point of \(K_n\) is its projection difference. The same choice of constants works for all \(0<\ell'\le\ell\) using \(\mu\) from \(\ell\) and the radius bound from \(\ell\).

Average (5) over \(y=Y\), and use (6). The average exponential factor is at most \(e^{-u^2n/(2M)}+e^{-c_1n/2}+e^{-n/(2H)}\), bounded by \(e^{-cn}\) for all sufficiently large \(n\). This proves (3) in the positive definite case. For singular \(X\), replace it by \(X+\sqrt\delta\,G_D\), independent standard Gaussian noise and \(0<\delta\le1\). Its marginal trace is bounded by \((B+1)n\); all constants were chosen uniformly under this bound. At each fixed \(D\) let \(\delta\downarrow0\). The Gaussian vectors \(X\) and \(X+Y\) have no mass on the boundary of \(K_D\): a coordinate is either a nondegenerate Gaussian or the deterministic value zero, not \(\pm\ell\). The probabilities therefore converge, proving (3) also for singular \(X\).

## 4. Spectral selection and continuous-time passage

From the nonzero absolutely continuous part of \(\nu\), choose a nonzero symmetric submeasure \(\nu_0\le\nu\) with bounded density \(h\) and compact frequency support. For example take the minimum of the original density and 1 and restrict to a sufficiently large bounded symmetric interval. On the spectral torus compact support here means only restriction to its fixed bounded fundamental interval. Let \(X=f_\rho\), \(Y=f_{\nu_0}\) be independent. Sample both on the entire integer lattice in \([0,T]\), of size \(n=\lfloor T\rfloor+1\), even for a continuous-time process. For \(X\) the trace on this sample is \(n\rho(\mathbb R)\) (total torus mass in discrete time). For \(Y\) each variance is the positive total mass \(\nu_0(\mathbb R)\), and its sample covariance has bounded operator norm uniformly in \(n\), because for any real \(u_j\)
\[
 \operatorname{Var}\Big(\sum_j u_j Y_j\Big)
 =\int \Big|\sum_j u_j e^{ij\lambda}\Big|^2 h(\lambda)\,d\lambda
 \le 2\pi \left\|\sum_{k\in\mathbb Z} h(\,\cdot+2\pi k)\right\|_{L^\infty[-\pi,\pi)}
            \sum_j u_j^2.
\]
The periodization is bounded because only a uniformly finite number of shifts of the compact support meet any fundamental period. In the discrete-time setting simply use the torus density in place of its periodization. This verifies (2) exactly.

For any finite observation set containing these integer times, apply (3) with \(I\) that sample and the cube in **all** observation coordinates. For the independent extra process with spectrum \(\nu-\nu_0\), Anderson's inequality (or (4) without the distance term, and regularization for singular covariances) only decreases centered symmetric cube probability. Thus the same exponential-quotient bound holds when adding all of \(\nu\) rather than \(\nu_0\). In discrete time this already gives (1). In continuous time take increasing finite observation sets whose union is dense in \([0,T]\) and always contains the same integer sample \(I\). Both processes have continuous versions under \(\mathcal L\), so the decreasing limits of the closed cube probabilities are exactly the closed supremum-ball probabilities. The ratio bound is uniform in the full dimension and survives this limit. For a strict radius-\(\ell\) event, increase a closed radius \(\ell'<\ell\) to \(\ell\); the constants for (3) were uniform for all such positive \(\ell'\). This proves (1) with either convention and completes the exact strictness classification upon taking the exponents.

## 5. Prior and scope

- N. D. Feldheim, O. N. Feldheim and S. Mukherjee, *Persistence and ball exponents for Gaussian stationary processes*, [CPAM, DOI 10.1002/cpa.22255](https://onlinelibrary.wiley.com/doi/10.1002/cpa.22255) and [authors' PDF, Theorems 2–3 and Remark 4](https://u.cs.biu.ac.il/~feldhen/Papers/FFM.pdf), establish the exponent framework, monotonicity and equality for singular addition; they explicitly ask for the converse equality classification. Their Theorem 2 already resolves the special case with purely singular base \(\rho\) by the positivity criterion, not the general positive-to-larger case. Their persistence discussion and the one-sided requirement \(\nu'(0)=0\) are not used in (1). In the asymmetric one-sided event the separation of two opposed cubes used above is no longer available.
- The Prékopa–Leindler inequality is standard; see the primary exposition of [Brascamp and Lieb, 1976](https://www.sciencedirect.com/science/article/pii/0022123676900045). Gaussian Lipschitz concentration and the Gaussian Poincaré inequality here are their usual finite-dimensional statements for a linear image of a standard Gaussian vector.
- Initial targeted searches for the strict equality question, for recent arXiv work on Gaussian ball exponents, and for this FFM result did not identify a resolution of the full ball part. This is a bounded novelty screen. The exact finite-window inequality (3) is stronger than asymptotic strictness and makes explicit neither global white-noise floor nor global covariance bound on the base process is needed.
