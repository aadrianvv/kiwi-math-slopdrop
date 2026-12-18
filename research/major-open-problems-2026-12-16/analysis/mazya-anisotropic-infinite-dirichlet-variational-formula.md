# The blowing-up variational formula for the anisotropic infinite Dirichlet eigenvalue

Research addendum, 18 December 2026. Independently checked within the project; not externally refereed. Same project as [the all-\(p\) infinite Dirichlet eigenpair theorem](mazya-anisotropic-infinite-dirichlet-all-p.md), not another problem count. The project's [earlier weak minimax appendix](mazya-anisotropic-large-p-laplace-weak-minimax.md) proves the stronger formula for distributional competitors without a local Lipschitz requirement; this addendum records a direct argument in the narrower class.

Use the hypotheses and notation of that theorem. Let \(\mathcal V\) consist of locally Lipschitz real \(v\) on \(\Omega\) with \(v(x)\to-\infty\) uniformly as \(d(x,\partial\Omega)\to0\). For \(v\in\mathcal V\) define
\[
 \underline c(v)=\sup\left\{c\in\mathbb R:
 \int_\Omega |Dv|^{p-2}Dv\cdot D\phi-\int_\Omega Q(x,Dv)\phi
                              \ge c\int_\Omega\phi
 \ \text{for all }0\le\phi\in C_c^\infty(\Omega)\right\}
\]
with supremum of the empty set \(-\infty\). This is the distributional lower value of \(-\Delta_p v-Q(x,Dv)\), and equals its infimum when the latter operator is a continuous function. Then
\[
                          \lambda=\sup_{v\in\mathcal V}\underline c(v).
\]
This gives the specified exploding-test variational formula in the [remark after Maz'ya's Problem 48, p.26](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=26). Leonori–Porretta's Theorem 2.16 is a related variational characterization using bounded subsolutions in their hypotheses; no such priority is claimed here.

The eigenfunction belongs to \(\mathcal V\) and gives \(\underline c(u)=\lambda\). Conversely, suppose \(\underline c(v)>\lambda\), take \(\lambda<c<\underline c(v)\), and set \(w=-v\), \(H(x,\xi)=Q(x,-\xi)\) and \(P_\mu=-\Delta_p+H+\mu\) with a constant term. Then \(P_c(w)\le0\) weakly. On a fixed small collar, the upper barrier of the main theorem, \(-a(x)\log(d-\delta)-(d-\delta)^\theta+C\), is a strict supersolution for \(P_c\). Choose \(C\) independent of small \(\delta\) to bound \(w\) at \(d=\rho\); the barrier diverges at the artificial \(d=\delta\), where \(w\) is locally bounded. Compare on the intervening compact subcollars by the main theorem's §1 weak comparisons and let \(\delta\downarrow0\). Thus \(w\le-a(x)\log d+O(1)\), without assuming it solves the equation or has a lower asymptotic.

Write \(w_*=-u\) for the large eigenfunction. Take \(0<k<1\) close enough to one so \(k^{p-1}c>\lambda\). Homogeneity and nonnegativity give
\[
 P_\lambda(k w)\le \lambda-k^{p-1}c-(1-k)k^{p-1}H(x,Dw)<0
\]
weakly. The upper collar bound for \(w\), and the two-sided one for \(w_*\), now imply \(k w-w_*\to-\infty\) at the boundary. The same holds after adding any constant \(C'\) to \(kw\), which does not change its equation. Weak comparison on a sufficiently large compact interior truncation shows \(kw+C'\le w_*\), for every \(C'\) (take the truncation to contain any one fixed interior point). This contradiction proves the formula.
