# Uniform double-exponential concentration for the greedy matching length

The [almost-sure greedy matching theorem](avis-davis-steele-greedy-matching-line-almost-sure-constant.md) identifies \(c_*=e^{-\gamma}/4\). For the same iid uniform sample and same total greedy length \(G_n\), in fact there are absolute positive constants \(c,C\) such that, for \(n\ge2,\ x\ge0\),
\[
                  \Pr\big(|G_n-c_*\log n|>x\big)
                       \le C\exp[-c e^{c x}].                        \tag{1}
\]
In particular \(\mathbb E G_n=c_*\log n+O(1)\) and \(\sup_n\operatorname{Var}G_n<\infty\), sharpening the prior expected order of [Frieze–McDiarmid–Reed (1990)](https://www.math.cmu.edu/~af1p/Texfiles/GREEDYMATCH.pdf#page=1). This is the same Avis–Davis–Steele package, not a second result count. We use the survivor renewal, its uniform normalized exponential gap and residual moments, and the deterministic discrepancy of at most two at the endpoints of an interval, all proved in the linked manuscript.

**Renewal counts.** In a rate-one Poisson line let \(N_n(t)\) count its full-line cutoff survivors in \([0,n]\), \(\rho_t\) be their intensity, and \(L=n\rho_t\). The gap mean is \(1/\rho_t\asymp 1+t\). Uniformly for \(0\le t\le n\),
\[
       \Pr(|N_n(t)-L|>y(\sqrt L+1))\le C_0e^{-c_0 y}\quad(y\ge1).
\]
Indeed normalized gap sums have the Bernstein estimate
\(\Pr(|\sum_{j=1}^m(\rho_t D_{t,j}-1)|>u)\le2e^{-c\min(u^2/m,u)}\)
by their uniform exponential moment. If the count is more than \(L+d\), a sum of \(m=L+d+O(1)\) gaps must fall below \(L\) in the normalized units. Its cost exponent is at least a constant times \(d^2/(L+d)\), which is at least a constant times \(y\) for \(d=y(\sqrt L+1)\), after absorbing bounded roundings. If the count is less than \(L-d\), either the normalized residual exceeds \(d/2\), or a sum with \(m=L-d+O(1)\) has an upper deviation of order \(d\). If the lower threshold is nonpositive that event is empty. The residual and sum bounds give the same asserted bound in all cases. Here \(L\) is bounded away from zero because \(t\le n\).

Write
\[
 A(T)=\frac1n\int_0^T(N_n(t)-n\rho_t)\,dt,\qquad
 W(T)=\frac1n\int_0^T(\sqrt{n\rho_t}+1)\,dt\le C\sqrt{T/n}.
\]
The displayed count estimate gives a uniform exponential moment for \(|N_n(t)-L|/(\sqrt L+1)\). Jensen with the positive weights proportional to \(\sqrt{n\rho_t}+1\) thus gives
\[
                       \mathbb E\exp[c\,|A(T)|/W(T)]\le C             \tag{2}
\]
without needing any independence across cutoff times.

**Fixed observation interval.** Let \(P_n\) be the total greedy length of the Poisson points in \([0,n]\), divided by \(n\). The integral of clipped survivor counts, subtracting the count parity, gives \(P_n\) as in the main manuscript. The discrepancy bound at both ends shows that the contribution up to \(T\) is
\(\frac12\int_0^T\rho_t\,dt+\frac12 A(T)+O(1)\).
The contribution above \(T\) is between zero and \(\frac12\log(n/T)+\frac12\) by spacing of survivors. Take \(T=n e^{-\alpha x}\), with \(\alpha>0\) a sufficiently small fixed constant. When \(T\ge1\), the deterministic early center is \(c_*\log n-c_*\alpha x+O(1)\). Thus \(|P_n-c_*\log n|>x-O(1)\), for all large \(x\) and small enough \(\alpha\), forces \(|A(T)|\ge c x\). By (2) its probability is at most \(C\exp[-c x e^{\alpha x/2}]\).

**Exact fixed sample size.** In the same unit-rate Poisson line, let \(S\) be the \((n+1)\)-st arrival to the right of zero. The first \(n\) arrivals divided by \(S\) are iid uniform order statistics on \([0,1]\), because \(n+1\) normalized iid exponential spacings are uniform on the simplex. Hence \(G_n\) in law equals the greedy length on \([0,S)\) divided by \(S\). With probability at least \(1-Ce^{-c\sqrt n}\), one has \(|S-n|\le n^{3/4}\) and there are at most \(4n^{3/4}\) original points in \([n-n^{3/4},n+n^{3/4}]\), and at most \(2n\) in \([0,n+n^{3/4}]\), by ordinary Poisson and gamma Chernoff bounds. On this event the two full-line survivor counts in the windows \([0,n]\) and \([0,S)\) differ by at most \(4n^{3/4}\) for \(t\le1\), and by at most \(1+|S-n|/t\) for \(t\ge1\). Their integral difference, divided by \(n\), on the common time range \(0\le t\le\min(n,S)\) is \(O(1)\). The different time endpoints add \(O(|S-n|/n)\) by the same spacing bound, and changing the normalizing denominator adds \(O(n^{-1/4}(1+\log n))\) since the full integral divided by \(n\) is \(O(1+\log n)\). Finally, clipping the process at each interval and subtracting the parity costs only \(O(1)\), by the deterministic discrepancy bound. This proves \(|G_n-P_n|\le C\) on the high-probability event in this coupling.

The deterministic bound \(0\le G_n\le \frac12\log n+1\) follows by integrating \(\min(n,1+1/t)\) on \([0,1]\). Thus it is enough to consider \(x\le C_1\log n\) with fixed \(C_1\). Choose \(\alpha C_1<1/2\), so that the chosen \(T\ge1\) on that range, and use the fixed-interval deviation estimate plus the coupling exception \(Ce^{-c\sqrt n}\). Decreasing the absolute constants in the final exponent yields (1); bounded \(x\) and small \(n\) are covered by increasing \(C\). Integrating (1) gives the expectation and variance statements.
