# Foss–Hajek–Turlikov's success-only ALOHA Conjecture 2 is false

Foss, Hajek and Turlikov, *Doubly Randomized Protocols for a Random Multiple Access Channel with “Success–Nonsuccess” Feedback*, Problems of Information Transmission **52** (2016), 151–160, [§4, printed pp. 158–159](https://hajek.ece.illinois.edu/Papers/FossTurlikovHajek15.pdf#page=9), conjecture that **every** algorithm \(A_3(C,h,1-\varepsilon_h)\) stabilizes the channel at every input rate below \(e^{-1}\). Their Theorem 1 already gives the existence of a stable doubly randomized algorithm in a different class \(A_1\); we do not claim that existence result or refute it. The [arXiv version, §4](https://arxiv.org/pdf/1304.7626#page=9) has the same Conjecture 2. Targeted searches of the exact conjecture and subsequent minimal-feedback papers located no prior counterexample to this class. Chebunin–Foss [2019](https://doi.org/10.33048/semi.2019.16.128) concern stable protocols with another randomization and more general feedback, not stability of every \(A_3\).

**Theorem.** Take positive-rate iid Poisson arrivals, any \(C>0\), and
\[
 h(s)=s^a-1,\qquad \varepsilon(s)=\tfrac12s^{-b},\qquad
 \tfrac34<a<1,\quad 1-a<b<a/2 .
\]
These choices belong to the exact published class \(A_3\). For every \(\lambda>0\), including every \(0<\lambda<e^{-1}\), and every initial backlog and estimator, \(N_t+S_t\longrightarrow\infty\) almost surely. This is transience in the sense of their Definition 2. For example, \(a=9/10\), \(b=3/10\) suffice simultaneously for all these loads.

The mechanism is that when the two tested probabilities are too close, the random estimator steps create a second-order term that is stronger than their signed first-order correction. A concave-power correction of the backlog makes this second-order term exactly comparable to the number of successful transmissions.

## 1. The exact model and a workload with positive drift

Given the pre-slot state \((n,s)=(N_t,S_t)\), \(n\) is a nonnegative integer and \(s\ge1\). The fresh fair controller bit chooses \(p=(1-\varepsilon(s))/s\) or \(p=1/s\). Each backlogged packet independently transmits with probability \(p\). Let \(J\) be the indicator of exactly one transmission, and independently let \(A\sim\mathrm{Poisson}(\lambda)\) count new arrivals available at the next slot. Then \(N_{t+1}=n-J+A\). On failure \(S_{t+1}=s+C\); on a success with the smaller or larger probability it is \(s+h(s)\) or \(\max(1,s-h(s))\), respectively. Here \(s-h(s)\ge1\), so no truncation occurs. Both \(h(s)\) and \(s-h(s)\) are increasing to infinity, \(h(1)=0\), \(h(s)/s\to0\), and \(\varepsilon(s)\to0\), with \(h(s)\varepsilon(s)^2\to\infty\) since \(a-2b>0\). Thus no protocol assumption has been relaxed.

Write \(Q(n,p)=np(1-p)^{n-1}\), with \(Q(0,p)=0\) and the usual binomial interpretation at \(p=1\). The unconditional probabilities of smaller-probability and larger-probability successes are \(j_+(n,s)=\tfrac12Q(n,(1-\varepsilon(s))/s)\) and \(j_-(n,s)=\tfrac12Q(n,1/s)\); put \(j=j_++j_-\). The elementary uniform bounds are
\[
 0\le j\le\min(1,n/s),\qquad
 |j_+-j_-|=O(\varepsilon(s))\quad(s\to\infty).
\]
For the second bound, if \(0<p\le1/2\) and \(n\ge2\), \(p|\partial_p Q(n,p)|=np|1-np|(1-p)^{n-2}\le e\,np(1+np)e^{-np}\), uniformly bounded. The cases \(n=0,1\) are immediate. Integrate against \(d p/p\) between the two probabilities.

Put \(\gamma=2-2a\in(0,1/2)\), \(K=2/(\gamma(1-\gamma))\), and define the real coordinate
\[
     V(n,s)=n+F(s),\qquad F(s)=-K(s+R)^\gamma ,
\]
where \(R\ge1\) is fixed sufficiently large that \(K\gamma C R^{\gamma-1}<\lambda/4\). The failure term is always \(0\ge F(s+C)-F(s)\ge-\lambda/4\), and it tends to zero as \(s\to\infty\). Taylor expansion on the two success steps yields
\[
\begin{split}
 \mathbb E[\Delta V\mid n,s]
 &=\lambda-j+(1-j)(F(s+C)-F(s))\\
 &\quad +F'(s)h(s)(j_+-j_-)
       +\tfrac12F''(s)h(s)^2j
       +O\big(s^{\gamma-3}h(s)^3\big).
\end{split}
\]
The last bound is uniform in \(n\), since \(h(s)=o(s)\). The first-order success term is \(O(s^{1-a-b})=o(1)\); the remainder is \(O(s^{a-1})=o(1)\); and \(\tfrac12 F''(s)h(s)^2=1+o(1)\). Consequently the drift is \(\lambda+o(1)\) uniformly in \(n\) as \(s\to\infty\). Over any bounded interval of \(s\), both probabilities stay bounded below away from zero, so \(j\to0\) uniformly as \(n\to\infty\); the success jumps of \(F\) are uniformly bounded there. By the failure bound,
\[
                 \mathbb E[\Delta V\mid n,s]\ge \lambda/2
                    \quad\text{outside a fixed compact rectangle.} \tag{1}
\]
The opposite signs of the success increments do not cancel the \(\frac12F''h^2j\) contribution.

## 2. An inverse supermartingale and escape from every bounded set

A failure's \(F\)-jump is uniformly bounded. On success, \( |F(s\pm h(s))-F(s)|\le B(1+s^{1-a})\) for a fixed \(B\), by the mean-value theorem and \(h(s)=o(s)\), with the bounded-\(s\) part included in \(B\). Since \(A\) has a finite second moment, for another fixed constant \(B\),
\[
               \mathbb E[(\Delta V)^2\mid n,s]
                    \le B(1+s^\gamma j(n,s)). \tag{2}
\]
We use two regimes, because \(V\) need not be comparable to \(n+s\).

* If \(n\ge2K(s+R)^\gamma\), then \(n\le2V\), \(s^\gamma\le V/K\), and \(s^\gamma\min(1,n/s)\le n^\gamma\) by splitting at \(s=n\). Thus (2) is \(O(1+V^\gamma)\), and the actual negative jump is at most \(O(1+\sqrt V)\) in magnitude, since \(\Delta N\ge-1\).
* If \(n<2K(s+R)^\gamma\), then \(s^\gamma j\le n s^{\gamma-1}=O(s^{2\gamma-1})=O(1)\). Thus (2) is \(O(1)\). The deterministic negative-jump bound is not used in this regime.

Take \(f(v)=(1+v_+)^{-1/2}\). For sufficiently large \(v=V(n,s)\), split by \(\Delta V\ge-v/2\). On this event the Taylor error of \(f(v+\Delta V)-f(v)\) is at most \(O(v^{-5/2}(\Delta V)^2)\), since the whole segment lies above \(v/2\), even if the positive jump is unbounded. The complementary event is impossible in the first regime for sufficiently large \(v\); in the second its probability and truncated first absolute moment are \(O(v^{-2})\) and \(O(v^{-1})\), respectively, by (2). On this exceptional event the actual change of \(f\) is at most 1, and the cost of the omitted linear term is \(O(v^{-5/2})\). Combining with (1), since \(\gamma<1\),
\[
 \mathbb E[f(V+\Delta V)-f(V)\mid n,s]
 \le f'(v)\lambda/2+O(v^{-5/2}(1+v^\gamma))+O(v^{-2})<0
\]
for sufficiently large \(v\). All constants here are fixed once \(a,b,C,\lambda\) are fixed.

For every \(M\) above the drift cutoff, stop at the first time \(V\le M\). The bounded nonnegative inverse supermartingale shows, by first stopping at a finite time and then taking its limit,
\[
 \mathbb P_{(n,s)}(\text{ever hit } V\le M)
       \le \frac{f(V(n,s))}{f(M)}
           \quad\text{if }V(n,s)>M. \tag{3}
\]
This does not by itself use any ordering or irreducibility of the estimator state space.

Finally fix a bounded set \(B_0=\{n+s\le L\}\) and take \(M\) also above \(\sup_{B_0} V\). At a step begun in \(B_0\), the new estimator is at most \(L+C+h(L)\) (the empty case \(L<1\) is irrelevant), and \(N_{t+1}\ge A-1\). Therefore one sufficiently large Poisson arrival, with probability uniformly bounded below over \(B_0\), takes \(V\) above a fixed level \(M_1\) with \(f(M_1)\le f(M)/2\). By (3) the chance of never returning to \(B_0\) after that time is at least \(1/2\). Thus at each visit to \(B_0\) there is a uniform positive conditional probability of no further visit, and the strong Markov property gives finitely many visits almost surely. Taking all positive integer \(L\) proves \(N_t+S_t\to\infty\) almost surely, from every initial state. No claim about growth of either coordinate separately, or about the other proposed variable-step class \(A_2\), is needed.

**Integer estimator option.** The published definition of \(H\) expressly requires both \(h\) and \(s-h(s)\) to be *nondecreasing* (not strictly increasing). If an integer-state protocol is desired, take any positive integer \(C\) and use the piecewise linear interpolation of \(h(k)=\lfloor k^a\rfloor-1\) at positive integers \(k\), keeping the same \(\varepsilon\). The interpolation has slopes 0 or 1, so both monotonicity conditions hold, as do \(h(s)\sim s^a\), \(h(1)=0\), \(s-h(s)\ge1\), and both divergences in \(H\). An integer initial estimator then remains an integer forever. All of the proof used only \(h(s)\sim s^a\) at infinity and boundedness on compact sets, so it applies unchanged.
