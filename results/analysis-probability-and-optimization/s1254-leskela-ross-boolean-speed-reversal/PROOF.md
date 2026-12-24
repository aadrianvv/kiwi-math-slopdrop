# A doubly monotone hidden chain with a Boolean Ross reversal

Research manuscript, 18 December 2026. Internally proof-checked, not externally refereed.

[Leskelä, *Ross's second conjecture and supermodular stochastic ordering*, Queueing Systems 100 (2022), 213–215, Problem 2, p.214](https://acris.aalto.fi/ws/portalfiles/portal/89616571/Ross_s_second_conjecture_and_supermodular_stochastic_ordering.pdf#page=3) asks whether the mean stationary workload \(w(c)\) remains decreasing in speed \(c\) when the Cox rate has the form \(f(X(ct))\), where the hidden finite-state CTMC is stochastically monotone both forward and backward and \(f\) is Boolean or another deterministic function. **The answer is no even for literal \(f\in\{0,1\}\), constant service requirements, and a finite irreducible hidden chain with uniform stationary law.** We construct a strict reversal between \(c=1\) and \(c=3/2\).

The unrestricted conjecture goes back to Ross (1978). [Shmalo, *Finite-state counterexamples to Ross's second queueing conjecture*, arXiv:2609.25084, Theorem 2.1 and §3](https://arxiv.org/pdf/2609.25084) already proves an unrestricted finite-state reversal by a light-traffic correlation test, and explicitly leaves the deterministic-image question open on p.15. The new ingredient here is a doubly monotone hidden realization of a nearly rigid periodic Boolean intensity; the general Ross counterexamples, the correlation test, and the light-traffic coefficient are not new. Searches for the literal Problem 2, Boolean image constructions and later doubly monotone results found no exact overlap. Problems 3 and 4 concerning supermodular ordering of the intensity itself are not claimed.

## 1. A finite doubly monotone chain with an almost circular hidden phase

Fix an even integer \(N\ge2\), and a large \(L\ge3N\) for which \(L+1\) is divisible by \(N\). The ordered state space is \(\{0,\ldots,L\}\). Put a rate-one down arrow \(i\to j\) at exactly these ordered pairs:
* \(i\ge N\) and \(j=i-N\);
* \(j<i\) both in the lower end band \(\{0,\ldots,N-1\}\), or both in the upper end band \(\{L-N+1,\ldots,L\}\).

For every such arrow add one unit of rate along each upward unit edge from \(j\) to \(i\); thus it completes a directed cycle. Superpose all these cycle generators. The upward rate from \(i\) to \(i+1\) is precisely the number of down arrows crossing that cut. This construction is balanced at each state, hence the uniform measure is stationary. Every upward unit edge has positive rate (some length-\(N\) arrow crosses each cut), and every state can reach 0 by taking length-\(N\) down moves until in the lower band, then a final down arrow if needed. Thus the CTMC is irreducible and, under the uniform law, stationary ergodic.

We verify stochastic monotonicity directly by uniformization. Above two ordered starting states \(i<i'\), the rate from \(i\) to any common upper tail \(\{k,\dots,L\}\) with \(k>i'\) is zero, since all its upward jumps are nearest-neighbor. The rate from \(i'\) is nonnegative. Below \(i<i'\), consider a common lower tail \(\{0,\dots,k\}\) with \(k<i\). The length-\(N\) contribution where present is \(\mathbf1_{\{i-N\le k\}}\), decreasing as \(i\) rises. For starts in the lower band that arrow is absent but the rate is exactly \(k+1\) (every member of the lower tail has a direct arrow), so the inequality is preserved even across the lower interface. Within the upper band, the additional rate is \(\#\{j:L-N+1\le j\le k\}\), the same at both starts if both are in the band. It is zero for this comparison if the lower start is outside that band. These cases give the required nonincreasing lower-tail rates. Uniformize with rate at least twice the largest total exit rate: thresholds between the two starts are in the correct order as the hold probability is at least one half; other thresholds obey the rate comparisons just proved. The resulting stochastic matrix preserves order, hence so does its Poissonized semigroup.

For the uniform law, the reversed generator is the transpose. The down-arrow collection is unchanged by reversing arrow orientation and then reflecting the states by \(i\mapsto L-i\); the upward cut rates also match by reflection, being counts of those arrows. Consequently reflecting the reversed generator yields the original generator. Reflection reverses both the input order and the output stochastic order, so the time-reversed semigroup is monotone as well.

In the bulk \(N\le i\le L-N\), the upward rate is exactly \(N\) (exactly \(N\) length-\(N\) arrows cross the upward cut, no end-band arrows), and the only downward jump is by \(N\), at rate one. Modulo \(N\), the latter is invisible. On a bounded time interval \([0,T]\), the hidden phase \(X(t)\bmod N\) can therefore be coupled until leaving the bulk to the process \(Z(t)=Z(0)+A(t)\pmod N\), with \(A\) an independent Poisson process of rate \(N\) and \(Z(0)=X(0)\bmod N\) exactly uniform. Use the independent rate-\(N\) upward and rate-one downward clocks in the bulk. For fixed \(N\), the full chain has rates bounded by a constant depending only on \(N\) uniformly in \(L\), and jumps of size at most \(N\). Indeed each upward cut sees at most \(N\) long arrows and at most \(N^2\) end-band arrows, while each state has at most \(N\) down arrows. For each fixed integer \(h\), a uniform start is at distance at most \(Nh\) from the complement of the bulk with probability at most \(2N(h+2)/(L+1)\). If initially farther away, exiting before \(T\) requires more than \(h\) jumps; the uniformized Poisson count bounds this probability by a tail independent of \(L\) that vanishes as \(h\to\infty\). Take \(L\to\infty\) first and \(h\to\infty\) second. This proves convergence of the phase law on every compact time interval under the coupling, at fixed \(N\).

## 2. Strict increase of the light-traffic correlation coefficient

Use the Boolean readout \(f(i)=\mathbf1_{\{i\bmod N<N/2\}}\), of stationary mean \(1/2\). Define
\[
 I_{N,L}(c)=\int_0^1(1-u)\,\mathbb E[f(X(0))f(X(cu))]\,du .
\]
On a uniformly initialized phase circle of size \(N\), the fraction belonging both to the first half and to its shift by \(k\) is exactly
\[
r(k/N),\qquad r(t)=\tfrac12-\operatorname{dist}(t,\mathbb Z).
\]
Thus, at fixed \(N\) and as \(L\to\infty\) through the stipulated subsequence, the correlation converges uniformly on bounded times to \(\mathbb E r(A(t)/N)\). The function \(r\) is globally Lipschitz with constant one. The Poisson variance gives \(\left|\mathbb E r(A(t)/N)-r(t)\right|\le\sqrt{t/N}\). Hence \(I_{N,L}(c)\) can be made arbitrarily close to \(I(c)=\int_0^1(1-u)r(cu)\,du\) by taking large even \(N\) and then large \(L\).

On \([0,1]\), \(r(u)=r(1-u)\), its integral is \(1/4\), and its \(u\)-weighted integral is \(1/8\). Consequently
\[
 I(1)=\tfrac18,\qquad
 I(3/2)=\tfrac49\left[\tfrac32\cdot\tfrac14-\tfrac18
                               +\int_0^{1/2}(1/2-s)^2\,ds\right]=\tfrac7{54}.
\]
The positive difference is \(1/216\). Fix finite \(N,L\) with \(I_{N,L}(3/2)-I_{N,L}(1)\ge1/432\).

## 3. From correlation to workload, with a literal Boolean rate

For clarity we give the short unit-service version of the light-traffic test (the more general primary result is Shmalo's Theorem 2.1). For now let arrivals be Cox of rate \(\varepsilon f(X(ct))\) with unit service sizes, \(0<\varepsilon<1\). On the same probability space obtain these arrivals by thinning an independent stationary homogeneous rate-\(\varepsilon\) Poisson process conditional on \(X\). At any time, the stationary workload \(V\) is the supremum over past-window counts minus window length, including zero. It is dominated by the homogeneous queue workload \(\bar V\). The latter has an exponential tail: for small \(s>0\), \(\varepsilon(e^s-1)-s<0\), so the exponential of \(s\) times past-window count minus length is a nonnegative supermartingale in window length. The maximal inequality gives an exponential bound for its supremum. Thus stability and all needed moments follow.

Writing at time zero \(S=\sum_{\text{arrival age }a<1}(1-a)\), the quantity \(V-S\) is nonnegative and increases when points are added. In fact adding a point of age \(a<1\) raises the supremum workload by at least \(1-a\): a past window approaching the old supremum either includes the new point, gaining one, or can be extended just past \(a\) at a loss of at most \(a+o(1)\) in its linear time term and with no other count loss. Points older than one only increase \(V\). Start from the empty configuration to obtain nonnegativity in finite windows and pass to infinite past windows with their increasing suprema (and \(S\) already fixed once the window exceeds one). In particular \(0\le V-S\le\bar V-\bar S\) with the corresponding homogeneous sum.

Stationary balance of \(V^2\) gives
\[
 \mathbb E V=\tfrac{\varepsilon}{2}\mathbb E f(X(0))
                         +\varepsilon\,\mathbb E[f(X(0))V].
\]
Indeed fluid service contributes \(-2V\,dt\), and an arrival jumps \(V^2\) by \(2V_-+1\); the Cox compensation formula applies by conditioning on the hidden path and using the prearrival workload. The same balance for the homogeneous process gives \(\mathbb E\bar V=\varepsilon/[2(1-\varepsilon)]\), while \(\mathbb E\bar S=\varepsilon/2\). Conditional Poisson expectation gives
\[
 \mathbb E[f(X(0))S]=\varepsilon I_{N,L}(c);
\]
the correlation at \(-cu\) equals the one at \(cu\) by stationarity and commutativity of the two factors, not by reversibility. Substituting yields the uniform estimate
\[
 w_\varepsilon(c)=\tfrac{\varepsilon}{4}
                 +\varepsilon^2 I_{N,L}(c)+R_\varepsilon(c),\qquad
 0\le R_\varepsilon(c)\le \frac{\varepsilon^3}{2(1-\varepsilon)}.
\]
Take, for example, \(\varepsilon=1/1000\), for which \(\varepsilon/[2(1-\varepsilon)]<1/432\). The fixed correlation gap now gives \(w_\varepsilon(3/2)>w_\varepsilon(1)\).

Finally make the deterministic function in the physical rate literally Boolean, if required rather than an amplitude times a Boolean. Change time units by \(s=\varepsilon t\), put \(X'(s)=X(s/\varepsilon)\), and let service sizes be the constant \(\varepsilon\). An arrival rate \(\varepsilon f(X(ct))\) in \(t\)-time becomes \(f(X'(cs))\) in \(s\)-time. Both stationary workload means are multiplied by \(\varepsilon\), preserving the strict inequality. Time rescaling preserves both stochastic monotonicities, stationarity and irreducibility of the hidden chain. Thus the counterexample has exactly the literal Boolean scope of Problem 2. \(\square\)
