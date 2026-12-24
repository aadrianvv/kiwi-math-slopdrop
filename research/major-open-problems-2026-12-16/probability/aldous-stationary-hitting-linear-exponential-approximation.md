# Optimal linear exponential approximation for a stationary Markov-chain hitting time

Research draft, 18 December 2026. Proposed proof, not externally refereed.

## 1. The question and answer

In [Mixing Times and Hitting Times (12 January 2010), Open Problem 1, PDF p. 8](https://www.stat.berkeley.edu/~aldous/Talks/MChitting.pdf#page=8), David Aldous asks for an optimal-order universal error for the same-mean exponential approximation to the first hitting time of a set, starting from stationarity, in terms of the mixing time divided by the mean hitting time. The source assumes finite-state continuous-time chains (PDF p. 4) and uses worst-start total-variation threshold \(1/(2e)\) (PDF p. 11). The theorem works at its exact threshold and also at threshold \(1/4\). No reversibility is assumed.

**Theorem.** Let \(X\) be an irreducible continuous-time Markov chain on a finite state space, with invariant law \(\pi\). Let \(A\) be a nonempty proper set and \(T=\inf\{t\ge0:X_t\in A\}\) under \(\mathbb P_\pi\), with \(m=\mathbb E_\pi T\). Put \(d(t)=\max_x\|P_t(x,\cdot)-\pi\|_{\mathrm{TV}}\). For \(s=\inf\{t:d(t)\le1/4\}\), or for any larger \(s\), we have
\[
\sup_{t\ge0}\left|\mathbb P_\pi(T>t)-e^{-t/m}\right|\le64s/m,\qquad
W_1\bigl(\mathcal L_\pi(T/m),\operatorname{Exp}(1)\bigr)\le 11s/m .
\]
A two-state reversible chain shows that linear order is optimal in both metrics, as \(s/m\to0\), even with either fixed mixing threshold. The constants here are not asserted optimal.

## 2. Proof by the residual mean

Write \(h(x)=\mathbb E_xT\), \(H=\max h\), and \(S(t)=\mathbb P_\pi(T>t)\). All means are finite by finite irreducibility. For TV of a zero-mass signed measure we use the supremum over events, equivalently half its total variation norm. Thus a function in \([0,H]\) pairs with it by at most \(H\) times TV. By the Markov property at time \(s\), \(h(x)\le s+P_sh(x)\), so
\[
H\le s+m+\tfrac14H,\qquad H\le\tfrac43(m+s).
\tag{1}
\]
The case \(s>m\) is trivial by the bounds \(1\) for the first metric and \(2\) for the second, since the two nonnegative normalized laws both have mean one. Suppose \(s\le m\). For any \(u\ge s\) and any \(a\), (1) and \(d(u)\le d(s)\) show \(P_u h(a)\ge m-H/4\ge m/3\).

Define the survivor subprobability \(\mu_t(B)=\mathbb P_\pi(T>t,X_t\in B)\), and the marked first-hit probability \(F(dr,da)=\mathbb P_\pi(T\in dr,X_T\in da)\), with its atom at zero included. Before killing, the law at time \(t\) is \(\pi\), so the strong Markov property gives the exact identity
\[
\pi=\mu_t+\int_{[0,t]\times A}P_{t-r}(a,\cdot)\,F(dr,da).
\]
Center around \(\pi\) to conclude
\[
e(t):=\|\mu_t-S(t)\pi\|_{\mathrm{TV}}
\le\int_{[0,t]\times A}d(t-r)\,F(dr,da).
\tag{2}
\]
The worst two-start distance at time \(s\) is at most \(2d(s)\le1/2\). This is the TV contraction coefficient for zero-mass signed measures, by subtracting their normalized positive and negative parts and averaging over pairs of starts. Hence \(d(js)\le 2^{-j}\) for \(j\ge0\) and \(\int_0^\infty d(u)\,du\le 2s\). Tonelli in (2) gives
\[
\int_0^\infty e(t)\,dt\le2s.
\tag{3}
\]

A separate bound controls (2) uniformly. Put \(R(u)=\mathbb E_\pi(T-u)_+=\mu_u h\); this equality is the Markov property conditional on survival to \(u\). Integrating the strong Markov identity against \(h\) and using nonnegativity yields
\[
u\ \ge\ m-R(u)=\int_{[0,u]\times A}P_{u-r}h(a)\,F(dr,da).
\]
At \(u=t+s\) the integrand on \(r\le t\) is at least \(m/3\), and therefore \(\mathbb P_\pi(T\le t)\le3(t+s)/m\). By stationarity, the probability of a first hit in any interval of length \(s\) contained in \([0,\infty)\) is at most the probability of visiting \(A\) at least once in \([0,s]\), which is at most \(6s/m\). The same bound holds for a partial interval at zero. Partition the ages \(t-r\) in (2) into the half-open intervals \([js,(j+1)s)\). Each contributes at most \(2^{-j}(6s/m)\), including when \(r=0\), so
\[
\sup_{t\ge0}e(t)\le12s/m.
\tag{4}
\]

Define \(\varepsilon(t)=R(t)/m-S(t)\). Equations (1), (3), and (4) give
\[
|\varepsilon(t)|\le(H/m)e(t),\quad
\|\varepsilon\|_\infty\le32s/m,\quad \|\varepsilon\|_{L^1(dt)}\le16s/3 .
\]
Since \(R(0)=m\) and \(R'(t)=-S(t)\) almost everywhere, solving the scalar residual-mean equation yields
\[
R(t)/m=e^{-t/m}+m^{-1}\int_0^t e^{-(t-u)/m}\varepsilon(u)\,du .
\tag{5}
\]
The convolution kernel in (5) has integral one; the difference \(S(t)-e^{-t/m}\) is its convolution with \(\varepsilon\) minus \(\varepsilon(t)\). Its sup norm is thus at most \(2\|\varepsilon\|_\infty\), and its \(L^1(dt)\) norm at most \(2\|\varepsilon\|_1\) by Tonelli. For nonnegative scalar random variables of finite mean the Wasserstein distance is the integral of the absolute difference of the survival functions (as follows by monotone quantile coupling and the layer-cake formula). Dividing this last bound by \(m\) gives the second inequality. The generic equilibrium/residual-life Wasserstein inequality is an antecedent; see [Peköz–Röllin, Theorem 2.1 and §3.2](https://projecteuclid.org/journals/annals-of-probability/volume-39/issue-2/New-rates-for-exponential-approximation-and-the-theorems-of-R%C3%A9nyi/10.1214/10-AOP559.pdf#page=4). Their Markov-chain examples concern discrete singleton targets and different normalizations. The key point here is that the stationarity subtraction in (2) retains the age of each killed trajectory, avoiding a separate time cutoff at a growing multiple of mixing time.

## 3. Optimality and scope

Take the two-state chain with rates \(q(0,1)=p\), \(q(1,0)=1-p\), and \(A=\{1\}\). Then
\[
\pi(1)=p,\quad d(u)=(1-p)e^{-u}\quad(0<p<1/2),\quad
m=(1-p)/p,\quad S(mt)=(1-p)e^{-(1-p)t}.
\]
For either mixing threshold \(b=1/4\) or \(1/(2e)\), the corresponding \(s=\log((1-p)/b)\) tends to a positive constant. At \(t=0\) the Kolmogorov difference is \(p\). The difference of the normalized survival functions, divided by \(p\), converges uniformly on \(0\le t\le1/2\) to \((t-1)e^{-t}\), whose absolute integral there is positive. Thus the Wasserstein distance is also bounded below by a constant times \(s/m\) along this family.

Aldous's [1982 paper](https://doi.org/10.1016/0304-4149(82)90016-3) gives an explicit exponential approximation for general rapidly mixing chains. Theorem 1.4 gives order \((s/m)(1+\log_+(m/s))\) for the stationary Kolmogorov approximation at the same \(1/(2e)\) threshold, and an arbitrary-start one-sided estimate; Lemma 2.9 controls the quasi-stationary distance on the same logarithmic scale. The full article confirms the logarithm in the earlier bound. His [1983 Proposition 7.18 and discussion](https://www.numdam.org/item/SPS_1983__17__243_0/) and [author's book, Proposition B24.3](https://www.stat.berkeley.edu/users/aldous/Book2/book.pdf#page=50) state an unspecified universal vanishing error, and the 2010 question calls the earlier result crude and explicitly asks for the optimal order. [Aldous–Brown's reversible result, given as Proposition 3.23 of Aldous–Fill](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch3.S5.html), gives an error with constant one and the relaxation time in place of \(s\) under reversibility; there is no novelty claim for the reversible Kolmogorov order. [Oliveira, Theorem 3.1](https://www.stat.berkeley.edu/~aldous/260-FMIE/Papers/oliveira_12.pdf#page=14) supplies two-sided relative exponential tails and treats nonstationary starts, using a rare-hit hypothesis at a stricter mixing threshold; [Fernández–Manzo–Nardi–Scoppola, Theorem 2.3](https://arxiv.org/pdf/1406.2637#page=10) controls errors by rapid recurrence to a reference state or the target. Neither statement provides the linear bound in the fixed-threshold stationary TV mixing ratio displayed here. No relative-tail, arbitrary-initial-state, or conjecture about pair meetings is claimed.
