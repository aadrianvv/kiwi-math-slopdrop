# Exact profile for random Sidon set systems

This is a direct companion to [*Sharp asymptotics and generic factorization for Sidon set systems*](sidon-set-systems-simplex-reconstruction.md). It refines the constant-factor threshold in [Wötzel's withdrawn 2022 manuscript, Definition 8 and Theorem 9](https://arxiv.org/pdf/2211.14011v1#page=4); it does not discuss higher-fold sumsets.

Fix \(k\ge3\) and let \(\mathcal F_{N,p}\) contain each \(k\)-subset of \([N]\) independently with probability \(p\). Write \(M(\mathcal F)\) for the size of its largest Sidon subsystem. If \(Np\to c\in(0,\infty)\), then in probability
\[
 \frac{M(\mathcal F_{N,p})}{N^{k-1}}\longrightarrow
 \phi_k(c):=\frac1{(k-2)!}\int_0^1 t^{k-2}(1-e^{-c(1-t)})\,dt,\qquad
 \frac{M(\mathcal F_{N,p})}{|\mathcal F_{N,p}|}\longrightarrow
 g_k(c):=\frac{k!\phi_k(c)}{c}.
 \tag{1}
\]
Here the random size tends to infinity, so the ratio is well-defined with probability tending to one. The function \(g_k\) decreases continuously and strictly from \(1\) to \(0\). Therefore for fixed \(\delta\in(0,1)\) the sharp constant for the \(\delta\)-additivity threshold is the unique \(c_\delta\) satisfying \(g_k(c_\delta)=\delta\): the probability that every subfamily of size at least \(\delta|\mathcal F_{N,p}|\) contains a nontrivial sumset collision tends to one when \(Np\to c>c_\delta\), and zero when \(Np\to c<c_\delta\). This does not assert a limit at \(c=c_\delta\).

If \(Np\to0\) and \(p\binom Nk\to\infty\), then \(M/|\mathcal F_{N,p}|\to1\) in probability. If \(Np\to\infty\), then \(M/N^{k-1}\to1/(k-1)!\) and \(M/|\mathcal F_{N,p}|\sim k/(Np)\) in probability.

## Proof

For a deterministic family \(\mathcal F\), let \(X\) be the number of represented translation classes. From the structural theorem, one representative of each class, discarding \(O_k(N^{k-2})\) bad classes, gives
\[
 X-O_k(N^{k-2})\ \le M(\mathcal F)\ \le X+N-k .
 \tag{2}
\]
For the upper bound, for each represented shape of a Sidon subsystem collect the starting positions of its selected translates. Distinct shapes cannot have a common nonzero positive difference between their starting positions: such a difference would give a collision between the two cross-sums of shifted representatives. The number of positions in a shape is bounded by one plus the number of its distinct positive differences. All differences lie in \([N-k]\), so (2) follows. This is the same positive-difference argument as [Cilleruelo–Serra–Wötzel, proof of their Theorem 1.3](https://arxiv.org/pdf/1802.10511#page=3), now applied to the number of actually occupied classes.

A normalized \(k\)-shape of diameter \(d\) has \(N-d\) possible starting positions. There are \(\binom{d-1}{k-2}\) shapes of that diameter. Thus \(X\) is a sum of independent Bernoulli variables, from disjoint classes of sets, with
\[
 \mathbb EX=\sum_{d=k-1}^{N-1}\binom{d-1}{k-2}\bigl(1-(1-p)^{N-d}\bigr),
 \qquad \operatorname{Var}X\le\mathbb EX .
\]
At \(Np\to c\in(0,\infty)\) a Riemann sum gives \(\mathbb EX/N^{k-1}\to\phi_k(c)\); convergence of \((1-p)^{N-d}\) to \(e^{-c(1-d/N)}\) is uniform in \(d\). The variance bound and (2) give the first limit in (1), since \(k\ge3\). The binomial law of the family size gives \(|\mathcal F_{N,p}|/N^{k-1}\to c/k!\). For strict monotonicity note that \((1-e^{-cu})/c=\int_0^u e^{-cv}\,dv\) strictly decreases for every \(u>0\), and \(\int_0^1 t^{k-2}(1-t)\,dt=1/[k(k-1)]\) gives the limit \(g_k(0+)=1\). The limit at infinity is zero by bounding \(\phi_k\) by \(1/(k-1)!\). The threshold follows from the equivalence between \(\delta\)-additivity and \(M<\delta|\mathcal F|\).

At \(Np\to\infty\), classes with diameter at most \((1-\varepsilon)N\) are occupied with probability at least \(1-(1-p)^{\lfloor\varepsilon N\rfloor}\to1\), and the remaining classes constitute an arbitrarily small proportion as \(\varepsilon\downarrow0\). Concentration and (2) give the dense claims. At \(Np\to0\), the expected number of pairs of selected same-shape members is bounded by \((N/2)p^2\binom Nk=o(p\binom Nk)\). The expected number of selected bad members before deduplication is \(O_k(pN^{k-1})=o(p\binom Nk)\), since each bad shape contributes at most \(N\) available positions. Discard the bad members and extras of each occupied shape; Markov's inequality and binomial concentration show only a negligible proportion is deleted. No critical-ratio assertion for \(k=2\) is included: the \(N-k\) error in (2) need not be negligible there.