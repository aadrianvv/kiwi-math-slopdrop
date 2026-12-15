# Conditional posterior laws of the small eigenvalues

Companion to [the small-gap limits](SMALL-GAPS.md) and [the extended critical window](CRITICAL-LOCAL.md). This note does not claim almost-sure convergence, simultaneous convergence in observation time, or total variation of continuous point-process laws.

## 1. Conditional statement

Take deterministic simple connected $d$-regular graphs $G_n$ with $d\ge3$ fixed, girth tending to infinity, and $\lambda_2(L_G)\ge a>0$ eventually. Use the positive unnormalized Laplacian on counting measure. Let the data be the independent edge counts $\mathcal N=(N_e)$, $N_e\sim\mathrm{Pois}(t)$ at one time $t=t_n>0$. Given $\mathcal N$, draw independent $W_e\sim\mathrm{Gamma}(N_e+1,\mathrm{rate}\ t+\beta)$, with $\beta\ge0$ fixed. The eigenvalues are $0=\lambda_1<\lambda_2\le\cdots\le\lambda_n$. Put
$$
 \kappa=t e^t n^{-1/d},\qquad s_n=\frac{e^t n^{-1/d}}{t+\beta}.
$$
Consider either of the following regimes and associated point processes $\Xi_n$ and deterministic intensity measures $\Lambda$:

1. If $\kappa\to\kappa_0\in[0,\infty)$, use
$$
 \Xi_n=\sum_{j=2}^n\delta_{\lambda_j/s_n},\qquad
 \Lambda([0,b])=b^d H_d(d\kappa_0 b),\qquad
 H_d(z)=\sum_{k\ge0}\frac{z^k}{k!(k+d)!},\quad b\ge0.
$$
2. If $\kappa\to\infty$ with $\log\kappa=o(t)$, use
$$
 \Xi_n=\sum_{j=2}^n\delta_{\,2\sqrt{d\,t(t+\beta)\lambda_j}-b_n},
 \qquad \Lambda((-\infty,b])=e^b,\quad b\in\mathbb R,
$$
where $b_n$ is the deterministic centering of CRITICAL-LOCAL.md, (6), or any equivalent centering up to $o(1)$. In the smaller range $\log\kappa=o(\sqrt t)$ one can instead use just SMALL-GAPS.md, (2), independently of the extended proof.

**Theorem.** In each regime, the conditional distribution $\mathcal L(\Xi_n\mid\mathcal N)$ converges **in probability over the observations** to $\operatorname{PPP}(\Lambda)$, in the weak topology on laws of locally finite point measures with their vague topology. More precisely:

* For every bounded continuous real test $f$ on the point-measure space, the posterior expectation converges in $L^2$ over the observations to its deterministic Poisson expectation.
* For any finite list of disjoint intervals bounded above, including intervals unbounded to the left in regime 2, the conditional law of their count vector converges in probability in total variation to the corresponding independent Poisson vector.
* For each fixed $j\ge1$, the conditional distribution function of the transformed $\lambda_{j+1}$ converges uniformly in its real argument in probability to the $j$th Poisson-point distribution function. In particular the limiting conditional first-point survival functions are $\exp[-b^d H_d(d\kappa_0 b)]$ for $b\ge0$ in regime 1 and $\exp(-e^b)$ in regime 2.

## 2. Two posterior replicas and the same-center obstruction

Given all counts, take two conditionally independent posterior draws, using superscripts $1,2$. Across different edges, the triples $(N_e,W_e^1,W_e^2)$ are independent. The two posterior weights at a common edge are not independent unconditionally.

For a fixed vertex $x$ write $\pi_x^i=\sum_{y\sim x}W_{xy}^i$. If both sums are required to be at most $s$ and $A=(t+\beta)s$, then
$$
 \mathbb P(\pi_x^1\le s,\ \pi_x^2\le s)
 \le e^{-dt} A^{2d}\exp\{3(dt A^2)^{1/3}\}.
 \tag{1}
$$
Indeed, conditional on the $d$ incident counts, the two scaled sums are independent unit-rate gamma variables of the same shape $d+K$, where $K=\sum_{e\ni x}N_e\sim\mathrm{Pois}(dt)$. Bounding each gamma CDF by $A^{d+K}/(d+K)!$ gives
$$
 e^{-dt}A^{2d}\sum_{k\ge0}\frac{(dt A^2)^k}{k!((d+k)!)^2}
 \ \le\ e^{-dt}A^{2d}\sum_{k\ge0}\frac{(dt A^2)^k}{(k!)^3}.
$$
The series is bounded by the cube of $\exp((dt A^2)^{1/3})$ by retaining just the three equal indices in its positive triple expansion.

For any fixed bounded-above list of transformed thresholds, use the local events which approximate the eigenvalue counts in the two inputs. In regime 1 these are the weighted-degree events $\pi_x^i\le s_n b$ of SMALL-GAPS.md, §4. In regime 2 use $\mathcal E_x^i(b_n+b)$ of CRITICAL-LOCAL.md, (6), which by its (5) implies $\pi_x^i\le C b_n^2/[t(t+\beta)]$ for a fixed $C$. In the smaller explicit range of SMALL-GAPS.md, §4, the same implication holds directly for the transformed weighted-degree event with its centering $R_n$. We may increase the fixed upper threshold by any bounded amount in these estimates.

In regime 1 take $s=C s_n$ with $C>0$ above the fixed thresholds. Then $A=C e^t n^{-1/d}\to0$: for bounded $t$ this is immediate, while for large $t$ use $tA=C\kappa=O(1)$. Hence $dt A^2=O(A)$ and $ne^{-dt}A^{2d}=C^d A^d\to0$. This includes $t\downarrow0$ with $\beta=0$, when the raw scale need not tend to zero. In regime 2 write $R=b_n\sim d\log\kappa=o(t)$ and take $A=C R^2/t$. Multiplying (1) by $n$ gives at most
$$
 C^{2d}t^{-d}R^{4d}
       \exp\{-d\log\kappa+O_d((R^4/t)^{1/3})\}
     =o(1),
$$
since $(R^4/t)^{1/3}=o(R)$ and $R\to\infty$. Constants in the $O$ bound can depend on the fixed cutoff. Thus in every case a replicated local exceedance at the same center has probability $o(1/n)$, uniformly in the center.

## 3. Replicated Poisson convergence

Fix a finite list of disjoint bounded-above intervals in each replica, and count the local events in those intervals by differences of the nested local indicators. Intervals in different replicas need not be disjoint. The one-copy means converge to the indicated intensities, and every local upper-threshold probability is at most $n^{-1+o(1)}$ uniformly, by the two inputs. Each event uses only its star in regime 1 and in the smaller weighted-degree version of regime 2, and a ball of radius $O(\log t)$ in the extended regime 2. Thus there is a dependency radius $D_n$ such that two different centers at distance greater than $D_n$ use disjoint sets of edge triples. Balls of radius $D_n$ have size $n^{o(1)}$: the radius is fixed in the star case, and $t\sim(\log n)/d$ in the extended case.

Compute mixed factorial moments of fixed total order $k$ for the two replicas' count vectors. A tuple using one center twice within one replica is excluded by the factorial moment or has zero contribution by disjointness. A center can still occur once in each replica. Group the **distinct** centers into components by distance at most $D_n$. Different components use independent edge triples.

* A component consisting of one center used once contributes at most $O(1)$ after summing the center, by the one-copy means.
* A component consisting of one center used in both replicas contributes $o(1)$ after summing the center by (1). There is **no** neighborhood volume factor in this summation.
* A component containing at least two distinct centers has $n^{1+o(1)}$ possible placements for each fixed labeled shape, by rooting it and choosing successive vertices in balls of radius $D_n$. It forces small incident sums at two different centers, possibly in different replicas. This requires at least $2d-1$ distinct underlying edges to have small weights, each in at least one **specified** replica. For a shared edge impose only one of its two requirements. Distinct edge triples are independent, so the probability is at most $p^{2d-1}$, where $p\le n^{-1/d+o(1)}$ is the one-edge cutoff bound. In regime 1 this follows from the one-edge gamma-mixture bound with bounded $\kappa$; in regime 2 the raw cutoff is $o(1)$ and the one-edge upper bound is $\exp[-t+o(t)]$. Thus the total for such a component is $o(1)$.

For each fixed component type the sums can be bounded by the product of the indicated component sums, dropping the separation constraints after using independence. There are only finitely many types for fixed $k$. Hence all tuples with any exceptional component have vanishing total contribution. The remaining tuples have distinct well-separated centers, so their probabilities factor. Their summed product tends to the product of the one-copy means, because the excluded tuples number at most $n^{k-1+o(1)}$ and each product of separate marginal probabilities is at most $n^{-k+o(1)}$. This proves convergence of every joint factorial moment to those of **independent copies** of the Poisson process, first for the local count vectors. Bounded higher moments justify passage to subsequential limits, and the limiting Poisson vectors are moment-determinate.

In regime 1 and the smaller explicit version of regime 2, the deterministic robust core and order-statistic approximation of SMALL-GAPS.md, §§2–5, transfer to both replicas simultaneously by a union bound. Explicitly, in each copy the first finitely many transformed eigenvalues differ from the corresponding transformed degrees by $o_{\mathbb P}(1)$, and truncation at a large fixed order costs a vanishing Poisson tail below each fixed upper endpoint. Local counts in $\epsilon$-neighborhoods of the fixed thresholds have limiting means tending to zero as $\epsilon\downarrow0$. This gives joint replicated count convergence and excludes loss at the lower end. In extended regime 2 apply the count sandwich (10) of CRITICAL-LOCAL.md in both copies, and again let $\epsilon\downarrow0$ using the continuous limiting intensities. No conditional high-probability estimate is being assumed here: these are joint-law events for two replicas, each having the required marginal law. The replicated interval-count convergence and tightness on bounded sets give joint point-process convergence to independent copies, with the half-infinite threshold counts included.

## 4. Conditioning back on the observations

Let $\Xi_n^1,\Xi_n^2$ denote the replicated eigenvalue processes and let $\Xi$ have the limiting Poisson law. Conditional independence gives, for bounded continuous $f$,
$$
 \mathbb E\left[\left(\mathbb E[f(\Xi_n)\mid\mathcal N]\right)^2\right]
   =\mathbb E[f(\Xi_n^1)f(\Xi_n^2)]
   \ \longrightarrow\ (\mathbb E f(\Xi))^2.
$$
The first moment tends to $\mathbb E f(\Xi)$ as well. This proves the asserted $L^2$ convergence. Each weak neighborhood of the deterministic limit law contains a neighborhood specified by finitely many bounded continuous tests, so the random conditional laws converge in probability.

The same argument for an indicator of any particular count vector uses the replicated discrete count convergence instead of continuity of $f$. It gives $L^2$ convergence of each conditional atom probability. Truncate to a finite set carrying arbitrarily high limiting probability, and use that the remaining conditional mass is one minus its finite sum. This proves convergence in probability in total variation of the count-vector laws. Finally, the $j$th point lies at most at a given threshold exactly when its lower-tail count is at least $j$. The corresponding limiting distribution function is continuous. A finite grid with arbitrarily small increments in limiting probability, including two tail cuts, upgrades pointwise conditional convergence in probability to uniform convergence in probability by monotonicity. This proves all the stated conclusions.
