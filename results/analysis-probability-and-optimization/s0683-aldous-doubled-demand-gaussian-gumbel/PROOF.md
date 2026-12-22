# Gaussian fragmentation and Gumbel saturation in Aldous's doubled-demand design

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

[David Aldous's May 2003 congestion problem](https://www.stat.berkeley.edu/~aldous/Research/OP/congestion.html) asks for a tractable toy model in which both the marginal amount of traffic admitted and the largest spare-capacity component drop abruptly. His first concrete scenario upgrades a network at minimum cost to carry twice its initial traffic, then grows demands with mean and variance linear in the growth time. [Alec Kriebel, 21 October 2026](https://aleckriebel.com/research/designed-tree-congestion-fragmentation/) already gives a bounded-degree, doubled-design tree exhibiting the qualitative transition for every optimizer, with a sufficient outer window of order \(\sqrt{\log n/n}\). Its fixed random slopes have quadratic time variance, and the paper does not identify the critical marginal or component profile, or the limiting saturation times. We credit that existence result and analyze a different doubled-design tree with actual linear-variance growth. The contributions are the exact optimal spare components in the central window, the Gaussian crossover in both observables, and the joint centered and scaled Gumbel law of the two outer saturation times. This is an explicit toy model, not an assertion for arbitrary networks or the adaptive second scenario. [Aldous's 2005 slides, p. 5](https://www.stat.berkeley.edu/~aldous/Talks/Ottawa.pdf#page=5) explicitly distinguish easy tree models from his broader mean-field preference.

## 1. Model and result

Let \(n\ge3\), \(m=n-1\), and \(\ell_n\) be any positive integers tending to infinity. The physical tree has a path of \(n\) backbone vertices, at the \(i\)-th of which one spoke leads to a private \(\ell_n\)-vertex path (cluster \(i\)). Its maximum degree is three. There are no requests involving the backbone or within a cluster. Each unordered pair of clusters \(i,j\) has total offered traffic \(w_{ij}\), distributed equally over its \(\ell_n^2\) unordered pairs of vertices. Every demand uses its unique tree path, and fractional admission is permitted. Equivalently one can divide each offered pair into two opposite directed demands sharing the same physical capacities.

Initially \(w_{ij}(0)=1/m\), each spoke has capacity 1 and every other edge has capacity \(n+1\). Any fixed strictly positive linear prices for capacity increases give the same unique cheapest upgrade that supports double this particular matrix: raise each spoke to 2 and leave every other capacity alone. In fact the double matrix necessarily puts exactly 2 on each spoke, and its total volume is \(n\), bounding the load on every other edge. Fix the upgraded capacities permanently.

Fix \(0<a<1\), write \(\sigma=1-a\), take independent rate-one Poisson processes \(P_{ij}=P_{ji}\) for \(i<j\), and grow the offered matrix by
\[
 w_{ij}(t)=\frac{1+a t+\sigma P_{ij}(t)}m,\qquad
 R_i(t)=\sum_{j\ne i}w_{ij}(t)=1+a t+\frac{\sigma}{m}P_i(t),
 \quad P_i=\sum_{j\ne i}P_{ij}.
 \tag{1}
\]
Every offer is nondecreasing, and its multiplicative factor relative to the design offer has mean \(1+t\) and variance \(\sigma^2 t\). Mean traffic doubles at \(t=1\). Let \(F_n(t)\) be the maximum admitted total, retaining in the spare graph all original vertices and exactly the edges whose admitted load is strictly below capacity. For any optimum, let \(L_n(t)\) be this graph's largest component size divided by \(n(1+\ell_n)\).

Define the **frozen-offer marginal** \(r_n^{\rm fr}(t)\) by scaling the realized offer at time \(t\) by a scalar \(u\), taking the right derivative of optimal volume at \(u=1\), and dividing it by the realized total offer \(\sum_{i<j}w_{ij}(t)\). This is Aldous's deterministic demand-ray marginal applied to the current matrix. The actual stochastic growth clock has jumps; its **expected marginal** below is \(r_n^{\rm av}(t)=(2/n)\partial^+_t E F_n(t)\), using the exact expected offered-traffic slope \(n/2\), not a pathwise time derivative of a jump process.

**Central window.** For each fixed \(A<\infty\), with probability tending to one, simultaneously for all \(t=1+s/\sqrt m,\ |s|\le A\), every optimum admits exactly \(\min(R_i(t),2)\) at the \(i\)-th spoke. In particular the spare graph has one component consisting of the backbone and the clusters with \(R_i(t)<2\); each other cluster is its own component. Uniformly on bounded \(s\)-intervals, with \(G\) a standard normal,
\[
 \begin{split}
 L_n(1+s/\sqrt m),\ r_n^{\rm fr}(1+s/\sqrt m),\
        r_n^{\rm av}(1+s/\sqrt m)&\ \longrightarrow\ \Phi(-s/\sigma),\\
 \sqrt m\left(\frac{2F_n(1+s/\sqrt m)}n-2\right)
        &\ \longrightarrow\ E\min(s+\sigma G,0).
 \end{split}
 \tag{2}
\]
The random convergences are in probability, uniformly over optimizing flows, and the deterministic expected marginal convergence is uniform in the ordinary sense. The second line holds also with \(F_n\) replaced by \(E F_n\).

**Outer saturation times.** Let \(T_n^-\) be the first time a spoke is saturated, and \(T_n^+\) the first time all spokes are saturated. Precisely, from \(T_n^-\) on, every optimum has at least one saturated spoke, and before it every edge is slack. Define \(T_n^+\) as the first time the optimal value reaches \(n\). It is independent of the optimizing choice: before it no optimum saturates all spokes, and from it on every optimum does. Thus from \(T_n^+\) on the components are the backbone and the \(n\) individual clusters. Write
\[
 b_n=\sqrt{2\log n}-\frac{\log\log n+\log(4\pi)}{2\sqrt{2\log n}},
 \qquad d_n=\frac1{\sqrt{2\log n}}.
\]
Then
\[
 \left(\frac{\sqrt m(1-T_n^-)/\sigma-b_n}{d_n},
       \frac{\sqrt m(T_n^+-1)/\sigma-b_n}{d_n}\right)
 \ \Rightarrow\ (G_-,G_+),
 \tag{3}
\]
where \(G_-,G_+\) are independent standard Gumbels. In particular the full onset-to-completion width is asymptotic in probability to \(2\sigma\sqrt{2\log n/m}\), even though the macroscopic component and marginal cross over on the smaller \(m^{-1/2}\) scale.

## 2. Exact fractional admission by symmetric deletion

On the upgraded tree the admitted total is always at most \(n\): every admitted unit uses two spokes, each of capacity 2. Thus all nonspoke edges are strictly slack. Conversely, if admitted cluster-pair totals \(v_{ij}\in[0,w_{ij}]\) have row sums at most 2, distribute them proportionally over the corresponding vertex pairs. This gives a feasible physical flow. The upper bound on each admitted row is \(\min(R_i,2)\); if all these bounds can be attained together, the admitted total is \(\frac12\sum_i\min(R_i,2)\), and every optimum must attain each bound separately.

Here is a deterministic sufficient condition for simultaneous attainment, useful for any positive symmetric offers. Let \(e_i=(R_i-2)_+\), \(D=\sum e_i\), and \(e_*=\max e_i\). If \(D=0\), admit everything. If
\[
 D>4e_*,\qquad \frac{4e_*^2}{D}\le\min_{i<j} w_{ij},
 \tag{4}
\]
set \(e_{ij}=u_i u_j\) for \(i\ne j\), where \(U^2\in[D,2D]\) is chosen so that
\[
 \sum_i \frac{1-\sqrt{1-4e_i/U^2}}2=1,
 \qquad
 u_i=\frac{U-\sqrt{U^2-4e_i}}2 .
\]
The sum is continuous and decreasing in \(U^2\); its value is at least 1 at \(D\) and at most 1 at \(2D\), because \(z\le(1-\sqrt{1-4z})/2\le2z\) for \(0\le z\le1/4\). Therefore \(\sum_i u_i=U\) and \(u_i(U-u_i)=e_i\), giving row sums \(e_i\) for \((e_{ij})\). Since \(u_i\le2e_i/U\), each \(e_{ij}\le4e_*^2/D\). Take \(v_{ij}=w_{ij}-e_{ij}\). In particular,
\[
                        F_n(t)=\frac12\sum_i\min(R_i(t),2)
 \tag{5}
\]
wherever (4) holds, and the spare graph is then exact for all optimizers, including rows with \(R_i=2\).

## 3. Central window and the marginal along the growing clock

Put \(Z_i=(P_i(1)-m)/\sqrt m\) and \(t_n(s)=1+s/\sqrt m\). The \(Z_i\)'s are exchangeable. A single one tends to a standard Gaussian and every distinct pair tends to two independent Gaussians: subtract the shared \(P_{ij}(1)\), leaving independent Poisson variables of mean \(m-1\), then use the Poisson CLT. Thus any bounded continuous empirical test for \(Z_i\) converges in \(L^2\) to its normal expectation. The empirical CDF converges uniformly in probability by applying this reasoning to indicators at finitely many continuity thresholds and using monotonicity and the continuity of \(\Phi\). For the tests \(\min(s+\sigma z,0)\) and \((s+\sigma z)_+\), truncate using \(E Z_i^2=1\); a finite mesh in \(s\) and the common Lipschitz constant give convergence uniformly for bounded \(s\).

We will use the following stronger uniform coupling estimate. For \(h_n=C\sqrt{\log n/m}\) at any fixed \(C>0\), Poisson exponential maximal bounds (forward and backwards from 1) and a union bound over all \(n\) rows give
\[
 \max_i\sup_{|t-1|\le h_n}
     |P_i(t)-P_i(1)-m(t-1)|
   = O_{\mathbb P}\!\left(\sqrt{m h_n\log n}+\log n\right)
   =o_{\mathbb P}\!\left(\frac{\sqrt m}{\sqrt{\log n}}\right).
 \tag{6}
\]
Indeed each of the two increment processes after subtracting its deterministic mean has Poisson rate \(m\) over an interval of length \(h_n\), and the exponential martingale gives a two-tailed maximum bound \(2\exp(-c u^2/(m h_n+u))\); the backward increments have that same Poisson law, with either endpoint convention costing at most one jump in each row. In the central window, (6) shows \(\sqrt m(R_i(t_n(s))-2)=s+\sigma Z_i+o_{\mathbb P}(1)\) uniformly in \(i,s\). Therefore the fraction of slack rows converges uniformly to \(\Phi(-s/\sigma)\), and the averages of the scaled lower and upper excesses converge to the corresponding normal expectations. This argument also treats ties because the limiting CDF is continuous.

For the exact admission conditions, fix \(A\) and a sufficiently large constant \(C\). At \(t_n(-A)\) one has \(D\ge c_A n/\sqrt m\) with probability \(1-O(1/n)\), for a constant \(c_A>0\). Its expected value has this order with a strictly positive limiting coefficient from the single-row CLT and \(L^2\) bound. Its variance is \(O(1)\): replacing one independent \(P_{ij}(t_n(-A))\) by an independent copy changes \(D\) by at most \(2\sigma|P_{ij}-P'_{ij}|/m\), and the Efron–Stein bound sums the squares over \(nm/2\) pairs. Chebyshev proves the assertion. By a one-time Poisson Chernoff bound and a union bound at \(1+h_n\), with probability \(1-O(n^{-2})\) there, \(e_*\le C'\sqrt{\log n/m}\) for sufficiently large \(C'\). Both \(D\) and \(e_*\) are nondecreasing in \(t\). Thus on a single event of probability \(1-O(1/n)\), throughout \([t_n(-A),1+h_n]\) conditions (4) hold with strict margin: \(D/e_*\to\infty\) when \(e_*>0\), and \(4e_*^2/D=O(\log n/(n\sqrt m))=o(1/m)\le\min_{i<j}w_{ij}\). The latter minimum is at least \(1/m\) deterministically. The same sufficient condition holds at each such state after *any one additional Poisson jump*, since that changes at most two rows by \(\sigma/m\) each and only increases \(D\).

The backbone component size is \(n+\ell_n\#\{i:R_i(t)<2\}\); every other component has size \(\ell_n\). The largest-component fraction differs from the slack-row fraction by at most \(1/(1+\ell_n)+1/n\). Formula (5) and the empirical estimates yield the remaining value limit. Its expectation obeys the same convergence: both \(2F_n/n\) and the surrogate \(\frac1n\sum_i\min(R_i,2)\) lie in \([0,2]\), and their difference off the good event costs at most \(2\sqrt m\, O(1/n)=o(1)\) in the scaled expected value. The surrogate expectation converges uniformly by single-row normal convergence, uniform second moments at bounded \(s\) and the fact its scaled expectation is 1-Lipschitz in \(s\) (monotonic row inputs with expected slope 1). For the frozen-offer derivative, (4) persists locally for scalar multiples \(u\) of the matrix near \(u=1\), by strictness and continuity. Therefore (5), the right derivative at each cap, and the uniform bound \(R_i=2+o_{\mathbb P}(1)\) on central windows give
\[
 r_n^{\rm fr}(t)=\frac{\sum_{i:R_i(t)<2}R_i(t)}{\sum_i R_i(t)}
                =\frac{\#\{i:R_i(t)<2\}}n+o_{\mathbb P}(1).
\]

To verify the expected marginal for the actual growth clock, write \(F(t,p)\) for the optimal value at the deterministic vector of Poisson counts \(p\). Increasing the offer by a nonnegative vector increases the optimum by at most the total increase in the offer: truncate an optimum for the increased offer down to the old interface coordinate by coordinate. For fixed \(p\), \(F(t,p)\) is concave in \(t\) by mixing feasible flows, and its nonnegative right derivative is at most \(an/2\). Each upward Poisson jump increases \(F\) by at most \(\sigma/m\). Conditioning on independent future increments, the right derivative of \(E F_n(t)\) is therefore
\[
 E\!\left[\partial^+_t F(t,p)+
       \sum_{i<j}\big(F(t,p+\mathbf e_{ij})-F(t,p)\big)\right]_{p=P(t)}.
 \tag{7}
\]
For fixed \(n\) this follows by the zero/one/multiple jump decomposition over a small interval: expected jump count on the multiple-jump event is \(O(h^2)\), and the uniform Lipschitz bound handles drift differentiation and its \(O(h)\) change on single-jump events. The integrand in (7) is bounded by \(n/2\), as is its counterpart replacing \(F\) by (5). On the good event these integrands coincide, since strict (4) holds under a tiny drift increment and each of the single jumps. After multiplying by \(2/n\), their expectation difference is \(o(1)\) uniformly on the central window. The latter integrand evaluates to
\[
 r_n^{\rm av}(t)
 =a\,\mathbb P(R_1(t)<2)
    +m E\min\left(\frac{\sigma}{m},(2-R_1(t))_+\right)+o(1).
\]
The second term is between \(\sigma\mathbb P(R_1(t)\le2-\sigma/m)\) and \(\sigma\mathbb P(R_1(t)<2)\). These probabilities converge uniformly on bounded \(s\)-intervals to \(\Phi(-s/\sigma)\) by the normal limit, continuity and monotonicity in \(t\). This proves all of (2).

## 4. Earliest and latest saturation and their joint extremes

Let \(\tau_i=\inf\{t:R_i(t)\ge2\}\), finite since \(a>0\). Before \(\min_i\tau_i\), all offers can be admitted and every edge is slack. At or after \(\min_i\tau_i\), an optimum with all spokes slack would either admit everything (impossible with slack at a row whose offer reaches capacity), or leave some offer unfilled (then add a small amount to it, since all spokes and other edges have slack). Thus \(T_n^-=\min_i\tau_i\) exactly. No optimum can saturate all spokes before \(\max_i\tau_i\). With probability tending to one, \(\max_i\tau_i\in[t_n(-A),1+h_n]\) for any fixed \(A>0\) and large enough \(C\): the lower bound follows from the positive limiting fraction of slack rows at \(t_n(-A)\), and the upper bound from (6) and \(\max_i|Z_i|=O_{\mathbb P}(\sqrt{\log n})\) with a deterministic high-probability bound by Poisson Chernoff. On the good event of §3, (5) at \(\max_i\tau_i\) yields admitted volume \(n\), saturating all spokes for every optimum. This remains feasible at every later time because all offers are nondecreasing, and every optimum must again fill every spoke. One can outside this good event define \(T_n^+\) as the first time the admitted total is \(n\); a deterministic sufficiently late time permits uniform pair admissions \(2/m\), and the infimum is attained by right continuity and the Lipschitz dependence on offers. This gives the asserted equality \(T_n^+=\max_i\tau_i\) with probability tending to one.

All row crossings lie in \([1-h_n,1+h_n]\) with probability tending to one, by the same Chernoff bound and (6) choosing \(C\) large in comparison with the high-probability bound on \(\max_i|Z_i|/\sqrt{\log n}\). Indeed uniformly in that interval
\[
 R_i(t)-2=t-1+\frac{\sigma Z_i}{\sqrt m}
                     +o_{\mathbb P}\big((m\log n)^{-1/2}\big).
\]
Sandwiching each crossing between the zeros of the two affine functions with this uniform upper and lower error yields
\[
 \max_i\left|\tau_i-1+\frac{\sigma Z_i}{\sqrt m}\right|
                =o_{\mathbb P}\big((m\log n)^{-1/2}\big).
 \tag{8}
\]
The sandwich uses nondecreasing right-continuous loads and works across jumps.

For completeness, the extreme-value step accounts for the shared Poisson count in every pair of rows. Write \(u_n(x)=b_n+d_n x\). For fixed distinct rows \(i_1,\dots,i_k\), condition on the Poisson counts of the edges internal to them at time 1. Their remaining counts are independent Poisson variables of mean \(n-k\). The largest internal degree among the \(k\) selected rows is \(O_k(\log n)\) with failure probability \(o(n^{-k})\), by Poisson tails at bounded mean. On this event each upper threshold \(Z_i>u_n(x)\) or lower threshold \(Z_i<-u_n(y)\), after centering and scaling the independent exterior count, changes from its nominal standardized threshold by \(O_k(\log n/\sqrt m)\). The resulting individual conditional probabilities are uniformly \((1+o(1)) n^{-1}e^{-x}\) and \((1+o(1))n^{-1}e^{-y}\). To see this directly, Stirling's formula for a Poisson mean \(\mu=n-k\) approximates its local masses, uniformly for \(|j-\mu|\le C_0\sqrt{\mu\log n}\), by
\[
 \frac{1+O((1+(\log n)^{3/2})/\sqrt{\mu})}{\sqrt{2\pi\mu}}\,
       \exp\!\left(-\frac{(j-\mu)^2}{2\mu}\right).
\]
Take \(C_0\) large enough that the omitted tails are \(o(n^{-1})\) by a Poisson Chernoff estimate, and sum the local masses. The normal tail Riemann-sum relative error is \(O(\sqrt{\log n/\mu})\) by monotonicity, and a shift of order \(\log n/\sqrt m\) changes the normal tail by a factor tending to 1 by Mills' ratio. Mills' ratio at \(u_n(x)\) gives \(n(1-\Phi(u_n(x)))\to e^{-x}\); the lower tail is symmetric in its normal approximation.

The simultaneous probabilities for all fixed \(k\) distinct selected rows consequently factor to first order, with error \(o(n^{-k})\). A row cannot be both an upper and a lower exceedance. The \(k\)-th factorial moment of the total count of these two kinds of exceedance therefore tends to \((e^{-x}+e^{-y})^k\). The upper and lower finite Bonferroni sums for the zero-count probability, followed by the order tending to infinity, give
\[
 \mathbb P\!\left(\max Z_i\le u_n(x),\ -\min Z_i\le u_n(y)\right)
       \longrightarrow \exp(-e^{-x}-e^{-y}).
\]
Equations (8) and the two saturation identities prove (3).
