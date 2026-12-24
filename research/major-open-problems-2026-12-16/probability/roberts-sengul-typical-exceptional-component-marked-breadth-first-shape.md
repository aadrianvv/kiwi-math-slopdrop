# The marked breadth-first shape at typical exceptional times of critical dynamical Erdős–Rényi

Consider stationary \(G_n(t)\) with each edge resampled independently at rate one to Bernoulli \(1/n\), \(0\le t\le1\). Fix \(0<\beta<(8/3)^{1/3}\), put \(k=\lceil\beta n^{2/3}(\log n)^{1/3}\rceil\), and set
\[
 h=k^2/n,\qquad r=k^3/n^2,\qquad
 E_n=\{t: L_n(t)\ge k\},
\]
where \(L_n(t)\) is the largest component size. Given the entire dynamical path, sample \(t_n\) uniformly from \(E_n\) with respect to Lebesgue measure, with an arbitrary default on the event of zero measure. That event has probability tending to zero.

For a graph at this time, explore by ordinary FIFO breadth first, starting each new component at the least unseen label and breaking simultaneous discovery ties by label. Use the first explored largest component if there is a size tie. Let \(L\) be its size and \(\mathcal Q_n(u)\) its queue length divided by \(h\) after \(u L\) vertices have been examined in this component, with linear interpolation and the queue taken to be empty just before choosing its root. Each non-tree edge is marked when its earlier-examined endpoint is examined, with first coordinate the fraction of vertices of that component already examined and second coordinate \(j/h\) if its other endpoint is the \(j\)-th remaining queue member (not counting the currently examined vertex). Define \(\mathcal M_n=r^{-1}\sum\delta_{(u,j/h)}\) over these surplus edges. Then
\[
 \left(\frac{L}{k},\ \mathcal Q_n,\ \mathcal M_n\right)
 \ \xrightarrow{\mathbb P}\ 
 \left(1,\ q_*(u)=\frac{u(1-u)}{2},\
       {\bf1}_{\{0\le u\le1,\ 0\le y\le q_*(u)\}}\,du\,dy\right)
 \tag{1}
\]
with uniform topology for the queue and weak topology for finite measures. More precisely, given the dynamical path the conditional probability of any fixed neighborhood of this limit tends to one **in probability**; the same limit holds at a fixed time in \(G(n,1/n)\) when conditioned on \(L_n\ge k\). In particular the surplus edge count is asymptotic to \(r/12\sim \beta^3\log n/12\) for the pathwise-uniform exceptional-time sampling, and its marked step-time marginal has normalized density \(6u(1-u)\). The conclusion concerns the marked exploration and does not assert a metric-space limit or comparison in total variation of the full random graph laws.

**Scope and priority.** The third question of [Roberts–Şengül (2018), preprint pp. 2–3](https://arxiv.org/pdf/1610.06000#page=2) asks how the largest component looks at exceptional times and suggests agreement with the static law conditioned on a large component. [Roberts (2018), Theorem 1(b), Corollary 13 and Lemma 15](https://arxiv.org/pdf/1610.05485#page=9) gives the static size asymptotics and the static excess saddle at \(k^3/(12n^2)\); the unmarked static count center is not new here. [Aldous (1997), Theorem 3 and (31)](https://projecteuclid.org/journals/annals-of-probability/volume-25/issue-2/Brownian-excursions-critical-random-graphs-and-the-multiplicative-coalescent/10.1214/aop/1024404421.pdf) already gives the ordinary critical marked exploration limit at the fixed critical scale. [Bhamidi–Budhiraja–Ray (2026), §4](https://arxiv.org/pdf/2612.07606#page=11) give the weighted exponential-clock exploration MDP for the large-component event and the sharp maximum; their §1 explicitly leaves the exceptional component shape open. [Fernley–Kolesnik–Roberts (2026), Lemma 10](https://arxiv.org/pdf/2612.13603#page=8) provides the reweighted occupation bound used below, from which the logarithmic size of the ordinary exceptional occupation follows directly. The new conclusions are the marked FIFO shape at the growing exceptional scale and its transfer to sampling from the actual unweighted time set.

## 1. A path upper rate for the actual discovery queue

Work first with a static \(G(n,1/n)\). Let \(Q_i\) be the number of active vertices after examining vertex \(i\) in the global exploration order, with \(Q_0=0\). At each step inspect only edges to still-unseen vertices, not to other active vertices: such active–active edges do not affect FIFO discoveries. Given the past discovery information, the number \(\eta_i\) of new vertices is binomial with parameters \(n-i-(Q_{i-1}-1)_+\) and \(1/n\), and \(Q_i=(Q_{i-1}-1)_++\eta_i\). This is the ordinary [Nachmias–Peres exploration](https://arxiv.org/pdf/math/0512201#page=3). Put \(S_i=\sum_{j=1}^i(\eta_j-1)\), \(S_0=0\). The record minima of \(S\) that are strictly below the previous record are exactly the component completions: if the component begins after \(i_0\) vertices, \(Q_i=1+S_i-S_{i_0}\) from its first step through its completion (then both sides are zero). In particular
\[
 0\le Q_i-\left(S_i-\min_{j\le i}S_j\right)\le1 .
 \tag{2}
\]

On any fixed horizon \(T'>0\), the linearly interpolated \(S_{\lfloor kt\rfloor}/h\), \(0\le t\le T'\), satisfies the large-deviation upper bound at speed \(r\) with good rate
\[
 I_{T'}(f)=\frac12\int_0^{T'}(\dot f(t)+t)^2\,dt\quad\text{for absolutely continuous } f,\ f(0)=0,
 \tag{3}
\]
and \(+\infty\) otherwise. Here and below a linearly interpolated expression denotes interpolation of the exact grid values at \(i/k\).

For a direct proof use independent Bernoulli rows of length \(n-i\) at step \(i\), using the initial \(n-i-(Q_{i-1}-1)_+\) entries for \(\eta_i\). Then the full row sums \(\bar\eta_i\) are independent \({\rm Bin}(n-i,1/n)\) and \(\bar\eta_i\ge\eta_i\). Write \(\bar S=\sum(\bar\eta_i-1)\) and \(\bar Q\) for the queue recursion with the full row sums. Inductively \(Q_i\le\bar Q_i\); by (2) for the dominating recursion and the nonincreasing drift of \(\bar S\), \(\sup_{i\le T'k}\bar Q_i\le1+2\sup_{i\le T'k}|M_i|\) where \(M_i=\bar S_i-\mathbb E\bar S_i\). The independent centered-binomial Chernoff maximal inequality gives probability \(\le2e^{-c_{T'}B^2 r}\) that the latter queue exceeds \(Bh\), for any fixed \(B\) and large \(n\). On its complement, all discarded entries come from the last \(\lceil Bh\rceil\) positions in their rows. Their total is bounded by the sum of those fixed-position Bernoulli bits over all the rows, with mean \(O_{T',B}(kh/n)=O_{T',B}(r)\). For fixed \(\epsilon>0\) the chance this sum exceeds \(\epsilon h\) is at most \(\exp[-\epsilon h+O_{T',B}(r)]\) by the unit exponential tilt. Since \(r/h=k/n\to0\), and \(B\) can be arbitrarily large, the interpolated \(S/h\) and \(\bar S/h\) are exponentially equivalent at speed \(r\).

For completeness, on any fixed finite time partition the centered scaled increments \(M/h\) have limiting log mgf, divided by \(r\) with the exponential tilt multiplied by \(r\), equal to \(\frac12\sum_j(t_j-t_{j-1})\theta_j^2\). This follows by the per-row centered-binomial Taylor expansion at parameters \((r/h)\theta_j=o(1)\), using variance tending uniformly to 1 per row, \(k(r/h)^2=r\), and the cumulative cubic remainder \(o(r)\). The finite-dimensional upper bound is therefore the quadratic increment rate by Chernoff, with exponential tightness in the finite-dimensional space from the same bound. Between deterministic mesh points at distance at most \(\Delta\), the centered-binomial exponential martingale gives
\[
 \limsup_n r^{-1}\log\Pr\!\left(\text{one of these within-mesh oscillations of }M/h\text{ exceeds }\epsilon\right)
 \le -c\epsilon^2/\Delta ,
\]
for fixed \(\epsilon,\Delta>0\), by bounding both signs on each mesh piece and summing over the fixed number of pieces. Interpolation between integer times costs no more than the same within-mesh bound enlarged by the two neighboring grid points. Thus approximating paths by linear interpolation of successively fine mesh values is exponentially good. The piecewise-linear rate is the \(L^2/2\) cost of its derivative; bounded cost and fixed value at zero give uniform compactness, and weak lower semicontinuity of the derivative norm gives the path upper bound on closed sets. Explicitly one applies the finite-dimensional upper bound to paths at distance \(\le\epsilon\) from a closed set, and sends \(\Delta\) to zero then \(\epsilon\) to zero, using that compactness to pass the rate infima. Finally \(\mathbb E\bar S_{\lfloor kt\rfloor}/h\to-t^2/2\) uniformly. This proves (3).

## 2. A strict cost gap away from the single parabolic shape

A component of size at least \(k\) beginning after \(i_0\) examined vertices has \(S_{i_0+k}-S_{i_0}\ge-1\). For any fixed \(T>0\), take \(T'=T+2\); the early event \(i_0\le Tk\) therefore forces, up to \(1/h\), the existence of \(s\in[0,T]\) with \(f(s+1)\ge f(s)\) for the path in (3). For any such limiting path of finite cost,
\[
 I_{T'}(f)\ \ge\ \frac12\int_s^{s+1}(\dot f(t)+t)^2\,dt
   \ \ge\ \frac12(s+1/2)^2\ \ge\ \frac18 .
\]
Equality requires \(s=0\), \(\dot f(t)+t=1/2\) on \([0,1]\), and \(\dot f(t)+t=0\) elsewhere. The unique minimizing path \(f_*\) is \(q_*(t)\) on \([0,1]\) and \(-(t^2-1)/2\) after 1. By compactness of rate sublevels, excluding any fixed uniform neighborhood of \(f_*\) increases the infimum strictly above \(1/8\). The same holds with a sufficiently small fixed relaxation of \(f(s+1)\ge f(s)\) used in the upper bound before taking \(n\to\infty\), by compactness and continuity of the supremum of \(f(s+1)-f(s)\). Thus the static early event and a specified uniform departure from \(f_*\) have probability at most \(e^{-(1/8+c)r}\) for some \(c>0\).

There is an independent late-start bound: at a component root after at least \(Tk\) examinations, the unseen graph has its fresh independent-edge law on at most \(n-Tk\) vertices, conditional on the discovery information there. Births for the next component are dominated by independent \({\rm Bin}(\lfloor n-Tk\rfloor,1/n)\) trials. To keep the queue nonempty through \(k-1\) examinations the sum of those births must be at least \(k-1\); a Chernoff tilt of order \(Tk/n\) gives probability at most \(e^{-c_0T^2r}\) for an absolute \(c_0>0\) and large \(n\). A union over at most \(n\) possible start indices preserves an exponent strictly larger than \(1/8\) in units \(r\) by taking \(T\) a sufficiently large fixed constant depending on \(\beta\), since \(r/\log n\to\beta^3\). Any floor discrepancy at \(Tk\) can be absorbed in \(c_0\).

On paths close to \(f_*\), every early component of size at least \(k\) begins at \(i_0/k=o(1)\) and has length \(L/k=1+o(1)\), in the sense that errors tend uniformly to zero as the sup-norm tolerance to \(f_*\) tends to zero and \(n\to\infty\). For the start, \(f_*(s+1)-f_*(s)<0\) for every \(s>0\), so the feasible \(s\)'s tend to zero. For the length upper bound, at any fixed time \(1+\alpha\) after the global origin \(f_*(1+\alpha)<0=f_*(0)\); an excursion still in progress at \(1+\alpha\) would keep \(S\) at or above \(S_{i_0}-1\), impossible for small enough tolerance. Its required lower length already equals 1 after normalization. Finally the queue on that component is \(1+S_i-S_{i_0}\) until its end, with only the stated \(O(1)\) convention at the two endpoints, so uniformly on its own unit-time parametrization it tends to \(q_*\). For the chosen largest component, any failure of the size and queue conclusions by a fixed positive tolerance, together with the event \(L_n\ge k\), consequently costs at most \(e^{-(1/8+c)r}\) for a possibly smaller \(c>0\).

## 3. Unexplored surplus edges and their two-dimensional intensity

Conditional on all discovery information, every edge from the currently examined vertex to another already active vertex (before discovering new vertices at that step) has not been tested. Their unordered pairs are distinct over all these steps, and these deferred indicators remain independent Bernoulli \(1/n\) conditional on the discovery information; adaptive choices of which bits to expose only depend on bits previously exposed. Each open deferred edge is a non-tree edge, and every non-tree edge of a component is counted in this way, since the only open edge to a previously unseen vertex is the discovery edge of that vertex at its first discovery. At the \(j\)-th examination inside a chosen component the number of eligible edges is \((Q_{i_0+j-1}-1)_+\); their second coordinates are the grid from \(1/h\) to that quantity divided by \(h\). The discovery information alone determines the choice of largest component and the positions of all its eligible marks.

For any fixed bounded continuous test function \(\phi\) on a compact rectangle containing \(0\le u\le1,\ 0\le y\le1\), on sufficiently good size and queue outcomes the conditional mean of \(\mathcal M_n(\phi)\) is within any prescribed tolerance of
\[
 \int_0^1\int_0^{q_*(u)}\phi(u,y)\,dy\,du .
\]
Indeed the exact conditional mean is the Riemann sum of \(\phi\) over the eligible marks divided by \(nr=kh\), with coordinate spacings \(1/L\) and \(1/h\), and \(L/k\to1\). Uniform queue approximation controls upper integration limits. On these outcomes the total conditional mean number of open deferred edges is \(O(r)\). Bernstein for independent bounded Bernoulli weighted marks shows that the probability of deviating from the conditional mean by a fixed tolerance on the \(1/r\) scale is at most \(2e^{-c_\phi r}\) (for a constant test use the corresponding binomial inequality). We may simultaneously impose finitely many weak-convergence tests; small enough size and queue tolerances ensure their supports lie in the same fixed compact rectangle. For every fixed neighborhood \(\mathcal U\) of the limit in (1), this and §2 give some \(c>0\) such that
\[
 \Pr_{G(n,1/n)}\bigl(L_n\ge k,\ (L/k,\mathcal Q_n,\mathcal M_n)\notin\mathcal U\bigr)
 \ \le\ n^{-\beta^3/8-c}.
 \tag{4}
\]
Here for the surplus bad event *on good discovery information* the conditional \(e^{-c_\phi r}\) is multiplied by \(\Pr(L_n\ge k)\), because the large-component event itself is determined by the discoveries. The latter probability is \(n^{-\beta^3/8+o(1)}\) by [Roberts 2018, Theorem 1(b)](https://arxiv.org/pdf/1610.05485#page=2). This proves the static conditional assertion and the extra polynomial gap needed for the unweighted dynamical transfer.

## 4. Transfer to actual pathwise exceptional times

The following use of the recent occupation theorem does not assign an extra result to the occupation exponent itself. Put \(\gamma_0=\beta^3/8<1/3\). By [Fernley–Kolesnik–Roberts, (17), Lemma 10 and the start of §4](https://arxiv.org/pdf/2612.13603#page=8), take \(b_n=n^{-1/3+\eta}\) with \(0<\eta<\min(1/6,1/3-\gamma_0)\), and let \(A_t=\{L_n(t)>\beta n^{2/3}(\log n)^{1/3}\}\), a subset of \(E_n\) at each time. Their weight \(Z_t={\bf1}_{A_t}/(\pi_n(G_n(t-b_n))\vee \ell_n)\) has \(\ell_n\ge n^{-\gamma_0-o(1)}\) and \(z_n=\mathbb E Z_t\to1\); \(\pi_n(g)\) is the conditional next-step probability of \(A\). One may extend the stationary trajectory to negative times, which does not change the path law on \([0,1]\). Their Lemma 10 with test \(1\) gives \(\int_0^1 Z_t\,dt/z_n\to1\) in \(L^2\), since \(b_n/\ell_n\to0\). As \(Z_t\le{\bf1}_{A_t}/\ell_n\), this proves
\[
 |E_n|_{\rm Leb}\ \ge\ n^{-\gamma_0-o(1)}\quad\text{with probability tending to one}.
\]
The corresponding upper at logarithmic precision follows by the static expectation and Markov. No extra weighting is used to sample \(t_n\): in each realized path, the measure of the bad subset in (4) has expectation at most \(n^{-\gamma_0-c}\) by stationarity and Fubini, so with probability tending to one it is at most \(n^{-\gamma_0-c/2}\). Divide by the ordinary \(|E_n|_{\rm Leb}\) lower bound. Thus the conditional bad probability tends to zero in probability, as claimed. This transfer needs only a static polynomial gap for each specified bad event; it does not assume static and dynamical laws of the whole graph are close in total variation.
