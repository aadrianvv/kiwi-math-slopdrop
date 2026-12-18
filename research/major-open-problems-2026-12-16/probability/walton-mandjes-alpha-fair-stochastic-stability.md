# Stochastic stability of weighted \(\alpha\)-fair bandwidth sharing with only finite mean file sizes

**Theorem.** Take a finite communication network with resources of positive finite capacities \(C_j\) and finitely many nonempty routes \(r\). Documents arrive on route \(r\) at an independent Poisson rate \(\lambda_r>0\), with independent strictly positive sizes of finite mean \(m_r\). At occupancy \(z=(z_r)\), optimize
\[
 \sum_{r:z_r>0} z_r U_r(\phi_r/z_r)
 \quad\text{over}\quad
 \phi_r\ge0,\quad \sum_{r:j\in r}\phi_r\le C_j,\quad
 \phi_r=0\ \ (z_r=0),
 \qquad U_r'(u)=\omega_r u^{-\alpha_r}
\]
where \(\omega_r>0,\ \alpha_r>0\) are fixed. Each route's rate \(\phi_r\) is shared equally among its active files. If \(\rho_r=\lambda_r m_r\) satisfies \(\sum_{r:j\in r}\rho_r<C_j\) at every resource, then the Markov process of actual finite lists of residual document sizes is **positive Harris recurrent**. From any finite initial state the expected hitting time of the empty state is finite. No \(1+\varepsilon\) moment, continuity of the file-size laws, or fluid limit is assumed. In particular this proves the common-\(\alpha\), positive-weights assertion asked in [Walton–Mandjes, 2011, Conjecture 1, printed p.245](https://link.springer.com/content/pdf/10.1007/s11134-011-9233-2.pdf#page=9), for all finite \(\alpha>0\), and allows route-dependent positive exponents as well. Files of size zero, if desired, can be ignored by independent thinning on each route; the displayed theorem directly matches their strictly positive size convention.

The literal arbitrary strictly concave utility version is false; see the final section. The stability proof is an exact jump-process use of the weighted tail functional of [Paganini–Tang–Ferragut–Andrew, 2012, equations (16), (20), Theorem 6](https://aferragu.github.io/assets/pdf/tac12.pdf#page=6). Their deterministic tail PDE calculation and the remaining stochastic scope are explicitly credited: their Corollary 14 requires a light-tail condition to transfer a fluid result; [Fu–Williams 2020](https://doi.org/10.1287/stsy.2019.0058) treats the measure-valued fluid model. Here we prove a drift inequality for the original **integer empirical tail**, and use a different stopped compactness/return argument.

## 1. Exact stochastic drift of the empirical tail functional

Write \(\mu_r=m_r^{-1}\) and \(G_r(u)=\mathbb P(B_r>u)\) for the size tail, so \(\mu_r\int_0^\infty G_r=1\). Choose \(\delta>0\) small enough that \(\bar\rho=(1+\delta)\rho\) is feasible and
\[
             (1-\delta)(1+\delta)^{\alpha_r+1}>1
                      \qquad \text{for every route }r.
\]
This is possible since the logarithmic derivative at zero of the left side is \(\alpha_r>0\) and there are finitely many routes. Choose \(k_r\in(0,\alpha_r)\) by \((\alpha_r/k_r)^{\alpha_r}=(1-\delta)(1+\delta)^{\alpha_r+1}\), and use the absolutely continuous bounded weight
\[
 b_r(u)=\left[1-\frac{k_r}{\alpha_r}\mu_r\int_0^uG_r(s)\,ds\right]^{-\alpha_r},
 \qquad b_r(0)=1,\quad
 b_r'=k_r\mu_r G_r b_r^{1+1/\alpha_r}\quad\text{a.e.}
\]
For a state \(x\), let \(F_r(u)=\#\{\text{route-}r\text{ residuals}>u\}\) and \(z_r=F_r(0)\). Write \(p_r=1+\alpha_r\) and define
\[
        L(x)=\sum_r L_r(x),\qquad
        L_r(x)=\frac{\omega_r}{p_r\bar\rho_r^{\alpha_r}}
                    \int_0^\infty F_r(u)^{p_r} b_r(u)\,du .
                                                                    \tag{2}
\]
It is finite for every finite state, since \(F_r^{p_r}\le z_r^{\alpha_r}F_r\) and \(\int F_r\) is its total residual work.

For a fixed nonempty route, abbreviate \(z=z_r,\ \phi=\phi_r,\ v=\phi/z,\ \alpha=\alpha_r,\ p=\alpha+1\), and drop the route subscripts on the other symbols. The allocation for active routes has \(\phi>0\): if \(0<\alpha<1\), the marginal at zero is infinite and one can move toward a feasible vector strictly positive on all active routes to gain more in the zero coordinates than one loses in the positive coordinates. If \(\alpha\ge1\), the utility at zero is \(-\infty\), so a maximizer is positive on all active routes. Existence comes from compact feasibility and the upper semicontinuous conventions at zero.

Until the next reset of occupancy, \(F_{t+h}(u)=F_t(u+vh)\). Translating the integral and differentiating gives the **exact** service derivative of the integral in (2):
\[
                 -v z^p -v \int_0^\infty F(u)^p b'(u)\,du .
\]
Indeed, after change of variable the integral starts at \(vh\); near zero the finite state has \(F(u)=z\); the translated \(b\) gives the second term by absolute continuity and bounded derivative. At a document completion the functional has no jump because the disappearing residual tends to zero; this holds also for simultaneous completions. Arrival of size \(B\) contributes exactly the integral of \((F+1)^p-F^p\) against \(b\) on \(0\le u<B\). Thus the arrival contribution to the mean instantaneous drift is
\[
            \lambda\int_0^\infty G(u)b(u)\big[(F(u)+1)^p-F(u)^p\big]\,du .
\]
For a nonnegative integer \(F\), the difference from \(pF^{p-1}\) is bounded by \(C_p(1+F^{(\alpha-1)_+})\): at \(F=0\) it equals 1; for \(F\ge1\) integrate the second derivative \(p(p-1)(F+s)^{p-2}\) over \(0\le s\le1\) with weight \(1-s\). In particular the error is uniformly bounded when \(0<\alpha\le1\), with no singular integral from the zero tail; for \(\alpha>1\) it grows one power more slowly. As \(b\) is bounded and \(\int G=m\), the route jump remainder is \(O(1+z^{(\alpha-1)_+})\). This step needs only the first moment, even though \(F\) is integer and the functional is nonlinear.

For clarity, the deterministic part after this replacement is bounded exactly as follows. Combining service and principal arrival terms gives, before the prefactor \(\omega/(p\bar\rho^\alpha)\),
\[
 -\phi z^\alpha
 +\int_0^\infty \mu G(u)b(u)\,
   F(u)^\alpha\!\left[(\alpha+1)\rho
     - k(\phi/z) b(u)^{1/\alpha} F(u)\right]\,du .
\]
For \(A>0\), the maximum over \(f\ge0\) of
\(f^\alpha[(\alpha+1)\rho-A f]\) is
\(\rho(\alpha\rho/A)^\alpha\), at \(f=\alpha\rho/A\).
With \(A=k(\phi/z)b^{1/\alpha}\) and \(\int\mu G=1\), the bound becomes
\[
 -\phi z^\alpha+(\alpha/k)^\alpha\rho^{\alpha+1}(z/\phi)^\alpha.
\]
By the choice of \(k\), and by convexity
\(\phi^{\alpha+1}\ge\bar\rho^{\alpha+1}+p\bar\rho^\alpha(\phi-\bar\rho)\),
multiplying by the route prefactor gives
\[
 \omega(z/\phi)^\alpha(\bar\rho-\phi)
       -\frac{\delta\omega\bar\rho}{p}(z/\phi)^\alpha .
\]
When \(z=0\) there is only the finite single-arrival drift already covered by the constant error. At a joint nonempty state, the optimizing bandwidth choice has the first-order inequality
\[
 \sum_{r:z_r>0}\omega_r(z_r/\phi_r)^{\alpha_r}(\bar\rho_r-\phi_r)\le0
\]
by testing the feasible vector \(\bar\rho\) restricted to the active coordinates; these are exactly the derivatives of the stated utility objective. All \(\phi_r\) are bounded above by a fixed capacity on their nonempty route. Therefore after summing and absorbing the lower-power arrival errors there are constants \(a>0,\ b<\infty\) such that
\[
                       \mathcal L L(x)\le b-a\sum_r z_r^{\alpha_r}.
                                                                    \tag{3}
\]
The factor \(1/p_r\) in (2) is what allows heterogeneous exponents: the first-order utility comparison is summed without route-dependent multiples of its derivative. This is an actual generator inequality, not an application of a fluid PDE to a discrete Markov state.

On each bounded deterministic time interval the path has at most its initial number plus its total Poisson arrivals of active files or service departures, and total residual work is bounded by the initial work plus cumulative arriving sizes. In particular \(\sup_{s\le t}L(X_s)\) has finite expectation: it is bounded by a fixed polynomial of the Poisson count times the sum of arriving sizes and initial work, and conditional on the count the latter sum has expectation bounded linearly in the count. Service variation is integrable by the translation formula, bounded \(b,b'\) with integrable \(b'\), and bounded rates; the arrival compensation is integrable by the displayed jump bound and finite first moments. Integrating deterministic segments and compensating the marked Poisson jumps therefore proves Dynkin's expectation inequality from (3) for every stopping time bounded by \(t\). No moment of a stationary workload or theorem on the domain of an unbounded generator is required.

## 2. Residual control and an expected return to the true empty state

Let \(N=\sum_r z_r\). For any fixed positive integer \(M\), let \(v_M>0\) be the minimum of the per-file rates \(\phi_r(z)/z_r\) over the finitely many vectors \(0<N\le M\) and their active routes; it is strictly positive by §1. For \(R>0\) use the truncated excess-work function
\[
        H_R(x)=\sum_{\text{files }j}(x_j-R)_+,\qquad
        d_R=\sum_r\lambda_r\mathbb E(B_r-R)_+\ \longrightarrow\ 0 .
\]
Its drift is
\[
 \mathcal L H_R=d_R-\sum_{r:z_r>0}\frac{\phi_r}{z_r}
                                 \#\{\text{route-}r\text{ residuals}>R\}
 \le d_R-v_M\,\mathbf1_{\{N\le M,\ \max x_j>R\}} .
                                                                    \tag{4}
\]
This holds on deterministic segments almost everywhere (crossing \(R\) is immaterial), and departures at 0 are continuous for \(H_R\). The jump compensation at bounded stops is justified even more directly by finite mean file sizes.

Define \(\tau=\inf\{t\ge0:X_t=\varnothing\}\) from any nonempty finite initial state \(x\), and stop (3), (4) at \(U=t\wedge\tau\). Let \(\mathcal K=\{N\le M,\ \text{all residuals}\le R\}\). Since \(\sum z_r^{\alpha_r}\) diverges uniformly as \(N\to\infty\) (at least one route holds \(N/|\mathcal R|\) files), choose \(M\) large so (3) and \(L\ge0\) give
\[
            \mathbb E_x\int_0^U\mathbf1_{\{N>M\}}ds
                      \le \tfrac14\mathbb E_x U+C_1 L(x).
\]
Then choose \(R\) large so (4), \(H_R\ge0\), and \(d_R\to0\) give
\[
 \mathbb E_x\int_0^U\mathbf1_{\{N\le M,\ \max x_j>R\}}ds
                       \le \tfrac14\mathbb E_x U+H_R(x)/v_M.
\]
Thus the expected time inside \(\mathcal K\) prior to the stop is at least
\(\frac12\mathbb E_x U-C_1 L(x)-H_R(x)/v_M\).
If \(s<\tau\) and \(X_s\in\mathcal K\), an arrival-free interval of length \(T_0=1+R/v_M\) empties the system: until each file exits its rate is at least \(v_M\), because departures cannot increase \(N\). The conditional probability of this interval is \(p_0=e^{-T_0\sum_r\lambda_r}>0\) by the Poisson input, irrespective of the actual residual state. Consequently
\[
 \begin{split}
  p_0\,\mathbb E_x\int_0^{t\wedge\tau}\mathbf1_{\mathcal K}(X_s)\,ds
   &\le\mathbb E_x\int_0^t\mathbf1_{\{s<\tau\le s+T_0\}}\,ds
    \le T_0 .
 \end{split}
\]
The last inequality is pathwise: for a given first hitting time, only the preceding \(T_0\) units of time can be counted. Letting \(t\to\infty\) proves the quantitative bound
\[
       \mathbb E_x\tau\le
       2\big[T_0/p_0+C_1 L(x)+H_R(x)/v_M\big]<\infty.               \tag{5}
\]
This proves a return estimate in the actual residual-size state space; controlling counts alone would not guarantee it.

Starting empty, wait for the first Poisson arrival, which has finite mean waiting time and a file of finite mean size. Both \(L\) and \(H_R\) for a singleton are bounded by a constant times its size, so (5) gives finite mean time back to empty. The empty states define independent identically distributed return cycles by Poisson strong Markov and independent future file marks. Normalizing the expected occupation measure of a cycle gives an invariant probability: time-shifting its integrated semigroup test changes the integral only by equal expected initial and post-regeneration segments. Every measurable set of positive cycle occupation measure is visited with positive probability per cycle, and every initial state has a.s. access to empty by (5); repeated independent cycles establish Harris recurrence for this measure. Thus the process is positive Harris recurrent, without a Feller, distributional smoothness, or nonlattice assumption. As a by-product, integration of (3) over the finite-mean cycles gives finite stationary \(\sum_r\mathbb E z_r^{\alpha_r}\), not a promise of finite stationary residual workload under only a finite size mean.

## 3. Exact literal boundary, and prior

The literal wording of Walton–Mandjes Conjecture 1 references utility optimization (2.2), whose §2.2 utilities are increasing and strictly concave, then immediately singles out weighted \(\alpha\)-fairness as the expected case and warns that other utilities may require additional restrictions. For the unrestricted wording, the following is a smooth perturbation of the *same* priority topology already in their §2.3.1 (credited there to Bonald–Massoulié); it should not be mistaken for a separate instability mechanism.

Use two unit-capacity resources with local routes 1 and 2 using one each and a cross-route 0 using both. Take \(U_1(u)=U_2(u)=4(1-e^{-u})\) and \(U_0(u)=1-e^{-u}\). These are bounded, smooth, strictly increasing and strictly concave, including at zero. Each feasible local per-file rate is in \([0,1]\), so its marginal optimized aggregate gain is at least \(4/e>1\), whereas the cross marginal is at most 1. If a local route is active and the cross route has positive allocated rate, moving a small amount from the cross route to that local route is feasible and strictly improves the objective. Thus the cross-route gets zero whenever any local route is active; local routes in progress always receive full unit rate. Take independent exponential sizes of mean 1 and loads \(\rho_1=\rho_2=1/2,\ \rho_0=1/3\). The load on each resource is \(5/6\). The local counts are two independent stable M/M/1 chains, both simultaneously empty an ergodic time fraction \((1-\rho_1)(1-\rho_2)=1/4\), the maximal cross service fraction. The cross workload grows at least as fast as cumulative arriving work minus that available service time; its asymptotic lower growth speed is \(1/3-1/4=1/12\) a.s. The unrestricted implication is therefore false even for exponential sizes, while the theorem resolves the full weighted finite positive common-\(\alpha\) question for general integrable sizes.

Paganini et al. explicitly distinguish their general fluid theorem from the light-tail stochastic Corollary 14, and identify extending the stochastic scope in their conclusion. Fu–Williams 2020 improves the rigor/range of the fluid argument, not this direct compound-Poisson calculation. Bonald–Massoulié's exponential-size result and Massoulié's proportional-fairness/phase-type work are special cases; Bramson's [max–min theorem](https://arxiv.org/abs/1010.3142) is a different allocation and higher-moment scope. Targeted primary searches for positive Harris recurrence of the weighted \(\alpha\)-fair general-document stochastic network with only finite means, including later references and the compared corpus, did not locate an exact prior. This theorem does not claim renewal input, the \(\alpha=0\) or \(\alpha=\infty\) endpoints, or sufficiency for arbitrary concave utilities.
