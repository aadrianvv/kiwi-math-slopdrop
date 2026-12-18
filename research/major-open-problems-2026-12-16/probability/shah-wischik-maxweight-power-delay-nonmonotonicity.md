# Nonmonotone mean delay for MaxWeight powers in a 3-by-3 input-queued switch

Research proof, 18 December 2026.

**Theorem.** There is a stable \(3\times3\) input-queued switch, with uniformly bounded iid arrival matrices across time and with distribution invariant under separate input and output permutations, such that its mean stationary delays satisfy
\[
 D_{1/2}<D_{2}>D_{3}.
\]
The inequalities hold for any fixed time-homogeneous MaxWeight tie rule at each of these three exponents. The entries of an arrival matrix are correlated, but all nine mean arrival rates are equal. This disproves the unrestricted finite-load assertion in [Shah–Wischik, *Ann. Appl. Probab.* 22 (2012), 70–127, Conjecture 3.1, p. 77](https://arxiv.org/pdf/1004.1995#page=8), whose stated direction predicts \(D_2\le D_3\). It does not answer their explicitly diffusion-scale Conjecture 8.4, or the question restricted to the independent per-packet Bernoulli traffic used in Keslassy–McKeown's motivating [2001 simulations, p. 5](https://yuba.stanford.edu/~nickm/papers/allerton2001.pdf#page=5). The arrival mechanism here is allowed by Shah–Wischik's general stationary-increments arrival assumptions (§2.3); bounded iid slot increments meet their uniform deviation requirement by a maximal Hoeffding bound. Their later discussion distinguishes earlier counterexamples for *general* switched networks from the input-queued-switch assertion (§8, before Conjecture 8.4). Targeted searches for the exact power monotonicity and Conjecture 3.1 did not find a previous input-queued-switch counterexample.

## 1. A deterministic burst

Use service before arrivals, as in Shah–Wischik's equation (5): a perfect matching \(M\) maximizing \(\sum_{ij}M_{ij}Q_{ij}^{\alpha}\) removes one packet from each of its currently nonempty selected queues, and then append the arrivals for the slot. Start from the single arrival matrix
\[
 B=\begin{pmatrix}0&4&3\\2&3&1\\2&0&0\end{pmatrix}
\]
and allow no more arrivals. At every nonempty state some matching has positive weight, so emptying takes at most the number of initial packets. Write each state row-major as a digit string and list the six matchings in column-permutation order \(123,132,213,231,312,321\). Below each maximizing permutation is numbered from 1 to 6 in this order. If two numbers are listed, they remove exactly the same packet.

| \(\alpha=2\) state | six scores | maximizer | total |
|---|---|---|---:|
| 043231200 | 9, 1, 20, 21, 13, 22 | 6 | 15 |
| 042221100 | 4, 1, 20, 18, 8, 9 | 3 | 12 |
| 032121100 | 4, 1, 10, 11, 5, 9 | 4 | 10 |
| 022120000 | 4, 0, 5, 4, 5, 8 | 6 | 7 |
| 021110000 | 1, 0, 5, 4, 2, 2 | 3 | 5 |
| 011010000 | 1, 0, 1, 1, 1, 2 | 6 | 3 |
| 010000000 | 0, 0, 1, 1, 0, 0 | 3 or 4 | 1 |

| \(\alpha=3\) state | six scores | maximizer | total |
|---|---|---|---:|
| 043231200 | 27, 1, 72, 73, 35, 62 | 4 | 15 |
| 033230100 | 27, 0, 35, 28, 35, 55 | 6 | 12 |
| 032220000 | 8, 0, 35, 27, 16, 16 | 3 | 9 |
| 022120000 | 8, 0, 9, 8, 9, 16 | 6 | 7 |
| 021110000 | 1, 0, 9, 8, 2, 2 | 3 | 5 |
| 011010000 | 1, 0, 1, 1, 1, 2 | 6 | 3 |
| 010000000 | 0, 0, 1, 1, 0, 0 | 3 or 4 | 1 |

At \(\alpha=1/2\), the first two maximizers are 6 and 4, so the chain is \(043231200\to042221100\to032220000\); it continues in the last five rows of the second table with exactly their listed maximizing matchings. To verify the first two steps, the scores are
\[
 (\sqrt3,1,2+\sqrt2,3+\sqrt2,\sqrt3+\sqrt2,2\sqrt3+\sqrt2),\qquad
 (\sqrt2,1,2+\sqrt2,4,2\sqrt2,1+2\sqrt2).
\]
For the later states in order, the maximal scores are \(\sqrt3+\sqrt2,\ 2\sqrt2,\ 1+\sqrt2,\ 2,\ 1\), uniquely at the indicated choices except for the last tie; these follow by direct addition. Equivalently all strict comparisons follow from \(1.414<\sqrt2<1.415\) and \(1.732<\sqrt3<1.733\), with the equal final scores exactly 1. The total occupancy rewards are therefore \(a_{1/2}=52,\ a_2=53,\ a_3=52\), independent of ties and unchanged by relabeling ports.

## 2. Transfer to a stationary queue

In each slot independently, with probability \(\lambda=10^{-6}\) append \(B\) relabeled by independent uniform input and output permutations; otherwise append nothing. Let \(K=15\) (the total batch size), so the input and output loads are all \(K\lambda/3<1\). The total occupancy is dominated to emptiness by the scalar chain serving one packet per nonempty slot and receiving \(K\) packets at each burst. This holds pathwise because every MaxWeight matching serves at least one packet when the switch is nonempty. The scalar busy duration \(\tau\) from \(r\) packets is the total progeny from \(r\) ancestors in a Galton–Watson process with offspring \(K\) with probability \(\lambda\), zero otherwise: index the future independent arrival trials by the successive packet service slots. For all \(\lambda\le1/(2K)\),
\[
 E\tau\le 2r,\qquad E\tau^2\le4r^2+4Kr .
 \tag{1}
\]
Indeed the one-ancestor mean is \((1-K\lambda)^{-1}\), and the variance is \(\operatorname{Var}(K\,\mathrm{Bernoulli}(\lambda))/(1-K\lambda)^3\le4K\). Its busy occupancy reward is at most \(\tau^2\) pathwise: each present packet will be served before the end, so at each step the occupancy is at most the number of remaining steps. Thus zero is recurrent with finite mean return and finite expected reward; the chain from any finite state hits zero. Starting at zero and regenerating gives the stationary class and its mean. A fixed randomized tie rule, if used, draws afresh conditional on the current state.

After an initial burst while empty the isolated no-further-arrival reward is \(a_\alpha\) and the system empties within \(K\) slots. A coupling with the true postburst busy cycle changes its reward only if an additional burst arrives during the first \(K\) slots, an event of probability at most \(K\lambda\). Stop at that first additional burst (if the actual busy cycle has already ended, the two rewards are equal). The reward before the extra burst is at most \(K^2\), and the postburst occupancy is at most \(2K\). Since all subsequent arrivals are independent of this stopping time and earlier information, (1) bounds the conditional expected remaining reward by \(24K^2\). The deterministic isolated reward is itself at most \(K^2\). It follows that the expected actual postburst reward is between \(a_\alpha-C\lambda\) and \(a_\alpha+C\lambda\), with \(C=26K^3=87750\). Its expected postburst duration is at most \(2K\) by (1).

One zero-to-next-zero regenerative cycle first takes one time step, and is followed with probability \(\lambda\) by this postburst busy cycle. Its mean length is in \([1,1+30\lambda]\), and its mean reward is \(\lambda(a_\alpha+e_\alpha)\) with \(|e_\alpha|\le C\lambda\). Thus mean stationary occupancy \(L_\alpha\) satisfies
\[
 L_2\ge\frac{\lambda(53-C\lambda)}{1+30\lambda},\qquad
 \max(L_{1/2},L_3)\le\lambda(52+C\lambda).
\]
The lower bound is strictly greater than the upper bound at \(\lambda=10^{-6}\) (subtract the bounds after multiplying by \((1+30\lambda)/\lambda\); the difference is at least \(1-177060\lambda-2632500\lambda^2>0\)). The arrival rate is the same positive \(15\lambda\) for each policy. Little's law gives the corresponding strict comparisons of mean queueing delay; any choice of counting the packet's own departure slot adds or subtracts the same unit convention at every exponent.
