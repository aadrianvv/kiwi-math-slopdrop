# Actual abundance fluctuations in the finite-torus infinite-allele voter model

**Campaign priority.** The [earlier spatial diversity manuscript](aldous-fill-voter-opinion-diversity-functional-central-limit.md) already proves joint age and actual-size Gaussian fluctuations, with independence of macroscopic masses, for positive limiting mutation strength. The additional claims here are uniform transfer when the mutation parameter vanishes but the expected early count still diverges, and the sparse crossover point process.

**Scope.** This is a companion to `aldous-fill-voter-new-opinions-torus-poisson-census.md`, applying its deterministic early-age Poisson approximation to *actual population sizes*, not assuming them equal to ages. [Bramson–Cox–Durrett, 1998, Theorems 1–3](https://doi.org/10.1214/aop/1022855647) already establish the triangular/uniform log-size profiles and histogram refinements for boxes in the infinite-system equilibrium, at observation sizes at least order \(\mu^{-1/2}\) (and larger for their local limits). The present statements concern the whole finite torus at Aldous–Fill's bounded coalescence-scale mutation rate, give fluctuations and the sparse crossover point process, and do not claim new infinite-box profile results.

**Theorem.** Use the exact finite torus and notation of the census: even side \(m\), fixed \(d\ge2\), \(n=m^d\), \(0<\theta_m=\mu_m\mathbb E_\pi H_0=O(1)\), \(T=n/(\log n)^8\), \(\lambda_m=\mu_m\int_0^T\mathbb E K_t\,dt\), and \(a_2=1/2,\ a_d=1\) for \(d\ge3\), so \(\lambda_m\sim a_d\theta_m\log n\). Write \(A_m(u)\) for the number of types of actual abundance at most \(n^u\) at stationarity, \(0\le u\le1\), and put \(p_2=2,\ p_d=1\) for \(d\ge3\). If \(\theta_m\log n\to\infty\), even if \(\theta_m\to0\), then
\[
  \left(\frac{A_m(u)-\mathbb E A_m(u)}{\sqrt{a_d\theta_m\log n}}\right)_{0\le u\le1}
                      \ \Rightarrow\ (W(u^{p_d}))_{0\le u\le1}            \tag{1}
\]
in \(D[0,1]\) with its \(J_1\) topology. The deterministic \(I_m(u)=\mu_m\int_0^{n^u\wedge T}\mathbb E K_t\,dt\) can instead be used for centering.

If \(\theta_m\log n\to z<\infty\), the largest type occupies \(1-o_{\mathbb P}(1)\) of the torus. After removing that type (ties may be broken arbitrarily), the random point measure of the other actual logarithmic abundances \(\log(\text{abundance})/\log n\) converges weakly on \([0,1]\) to the Poisson point process with intensity \(a_d z\,d(u^{p_d})\). The limit is empty when \(z=0\).

## 1. Uniform raw mass bounds without a cluster-size limit theorem

Let \(C_t(v)\) be the number of age-zero vertices whose *raw* coalescing ancestry, ignoring mutations, is at \(v\) at age \(t\). Over the arrows its law is the mass at time \(t\) of the ordinary voter cluster started from one seed at \(v\): reverse the direction of the time parameter in the voter-ancestry correspondence, equivalently regard the same path map as sending current vertices to their initial ancestors. Thus \(\mathbb P(C_t(v)>0)=\rho_t=n^{-1}\mathbb E K_t\); also \(\mathbb E C_t(v)=1\) by mass conservation and torus symmetry. Distinct-site negative occupation correlation, shown in §1 of the census, gives
\[
                       0\le -\rho_t'\le \rho_t^2,\qquad
                       \rho_t\ge(1+t)^{-1}.                              \tag{2}
\]
Indeed each raw coalescence removes one particle, in a jump involving two occupied endpoints. The total rate per vertex is one. Integrating the differential inequality from \(\rho_0=1\) gives the lower bound.

For \(s>0\) and \(u\rho_s<1\), the voter cluster survival union bound gives
\[
    \mathbb P(0<C_t(v)\le u)
          \le \frac{\rho_t-\rho_{t+s}}{1-u\rho_s}.                         \tag{3}
\]
In fact, conditional on its set at time \(t\), a clone of at most \(u\) sites has survival probability at most \(u\rho_s\) in the next \(s\) units: the process started from a set is the union, with shared arrows, of the clones from each site. A larger clone has survival probability at most one. Rearrange the resulting bound for \(\rho_{t+s}\). This requires no independence of the clone descendants.

Take \(t_0=(\log n)^6\). Uniformly for \(t_0\le t\le T\), set \(s=t/(\log n)^4\) and \(u=t/(\log n)^7\) in (3). The Cox upper bound in the census gives \(u\rho_s=O((\log n)^{-2})\) and \(s\rho_t=O((\log n)^{-3})\). By (2), \(\rho_t-\rho_{t+s}\le s\rho_t^2\). Conditional on occupancy, the lower-tail probability at \(u\) is therefore \(O((\log n)^{-3})\). The corresponding upper-tail probability at \(t(\log n)^4\) is \(O((\log n)^{-4})\), by Markov's inequality and \(\rho_t\ge1/(1+t)\). This yields an expected \(O(\lambda_m/(\log n)^3)=o(1)\) raw mutation marks of ages \([t_0,T]\) whose masses lie outside these two thresholds, by conditioning on the arrows and integrating the raw Poisson intensity.

Now consider any raw mutation mark at \((t,v)\) with raw mass \(C_t(v)>0\). Its actual population, including zero if it is not represented, consists of those descendants whose raw paths to the mark contain no younger mutation. Conditional on the copy arrows and the marked point in the Campbell calculation, the expected lost fraction is at most \(\mu_m t\), since each fixed descendant path has that probability bound. Markov's inequality gives chance at most \(2\mu_m t\) to lose more than half the raw mass. The expected number of marks with that loss before \(T\) is at most \(2\mu_m T\lambda_m=o(1)\). No mutual independence of descendant paths or mass errors is used. Therefore, outside a family of exceptional raw early marks of expected size \(o(1)\), every raw mark with \(t_0\le t\le T\) is represented and has actual abundance \(M\) satisfying
\[
         \frac{t}{2(\log n)^7}\le M\le t(\log n)^4,\qquad
                     |\log M-\log t|\le C\log\log n.                     \tag{4}
\]
Types younger than \(t_0\) have expected count \(O(\theta_m\log\log n)\), by integrating the bound on \(\mu_m\mathbb E K_t\) (in \(d=2\) it gives the smaller \(O(\theta_m(\log\log n)^2/\log n)\)). Older types after \(T\) have expected count \(O(1+\theta_m\log\log n)\) by the census.

## 2. Centered transfer with possibly vanishing \(\theta_m\)

Let \(Z_m(u)\) be the actual count of ages at most \(n^u\). The age process centered by \(I_m\) satisfies the same functional CLT with denominator \(\sqrt{\lambda_m}\) whenever \(\lambda_m\to\infty\). Indeed, the early Poisson approximation from the census remains valid for all bounded \(\theta_m\), its deterministic clock divided by \(\lambda_m\) converges uniformly to \(u^{p_d}\), and the expected residual late count \(O(1+\theta_m\log\log n)\) is \(o(\sqrt{\lambda_m})\):
\[
 \frac{1+\theta_m\log\log n}{\sqrt{\lambda_m}}
        \le O\!\left(\lambda_m^{-1/2}+\sqrt{\lambda_m}\frac{\log\log n}{\log n}\right)\longrightarrow0.
\]
By (4), the difference \(A_m(u)-Z_m(u)\) is bounded in absolute value by the number of young, old, and exceptional types, plus the number of raw ages in a logarithmic interval of length \(C'\log\log n\) about \(u\log n\). To control its maximum over \(u\), partition \([0,\log n]\) into \(J\asymp\log n/\log\log n\) bins of width of order \(\log\log n\); every comparison interval is covered by a fixed number of consecutive bins. For \(1\le t\le T\), the deterministic early Poisson intensity in coordinate \(x=\log t\) is \(\mu_m e^x\mathbb E K_{e^x}\,dx\), with density at most \(C\theta_m\) by the Cox bound and \(\tau_{0,m}\) calibration. Thus each bin mean is \(O(\theta_m\log\log n)=O(\lambda_m/J)\). For \(k=\lceil\varepsilon \sqrt{\lambda_m}\rceil\), a union bound and the Poisson factorial tail give
\[
 \mathbb P(\max_{\mathrm{bins}}\mathrm{count}\ge k)
    \le J\left(\frac{C\lambda_m}{Jk}\right)^k=o(1).
\]
Here \(k\to\infty\), \(\lambda_m=O(\log n)\), and \(C\lambda_m/(Jk)\le J^{-1/3}\) for all sufficiently large \(n\) (depending on \(\varepsilon\)). Use the joint-in-time TV approximation for raw early ages in the census to transfer this bound. Hence \(\sup_u|A_m(u)-Z_m(u)|=o_{\mathbb P}(\sqrt{\lambda_m})\).

For replacing the exact centering by the actual mean, no uniform-integrability assertion for the maximum is needed. At each fixed \(u\), the expected number of raw marks in its comparison interval is at most \(C\theta_m\log\log n\), simply by the deterministic expectation of raw marks. The same bound holds uniformly in that \(u\). Combining it with the young, late and exceptional expected counts and with the early-depletion estimate from the census gives
\[
                     \sup_u|\mathbb E A_m(u)-I_m(u)|
                          \le C(1+\theta_m\log\log n)+o(1)
                          =o(\sqrt{\lambda_m}).
\]
The Poisson functional CLT plus the uniform difference and centering bounds prove (1).

## 3. Sparse crossover and the single largest type

When \(\theta_m\log n\) is bounded, \(\theta_m\log\log n\to0\). The young age count tends to zero in mean. The late actual count is exactly one with probability tending to one: the raw late count \(L\) obeys \(\mathbb E(L-1)=O(\theta_m\log\log n)=o(1)\), and the probability that none survives to be represented is at most \(\mu_m T=o(1)\) (a chosen present vertex's raw path must have an early mark). The early count is tight. By (4), with probability tending to one every early type has abundance at most \(T(\log n)^4=n/(\log n)^4\). Consequently the single late type has fraction tending to one and is the largest with probability tending to one. The early Poisson process pushed forward by \(t\mapsto\log t/\log n\) (discarding \(t<1\), a negligible event here) has intensity measures whose cumulative functions converge to \(a_d z u^{p_d}\) by (3) of the census. This proves weak convergence of these Poisson point measures on \([0,1]\). The tight number of early points are moved by at most \(C\log\log n/\log n\) when the ages are replaced by actual abundances, again by (4). This proves the claimed point process after discarding the largest type.
