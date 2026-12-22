# Ties between favourite sites have density zero

Research manuscript, 17 December 2026. The full proof passed an independent adversarial audit; literature priority remains provisional.

Let \(S_0=0\) and let \(S_n\) have i.i.d. nondegenerate integer increments of mean zero and finite variance. Write \(L_n(x)=\sum_{j=0}^n1_{\{S_j=x\}}\), \(M_n=\max_xL_n(x)\), \(K_n=\{x:L_n(x)=M_n\}\), and \(\kappa_n=\sum_{k=1}^n1_{\{|K_k|\ge2\}}\). Then
\[
 \Pr(|K_n|\ge2)\ll n^{-1/4}\sqrt{\log(n+2)},\qquad
 \kappa_n=O\big(n^{3/4}(\log n)^{3/2+\eta}\big)\ \text{a.s. for all }\eta>0.       \tag{1}
\]
The same statements hold excluding \(j=0\) from \(L_n\). In particular \(\kappa_n/n\to0\) almost surely for simple symmetric walk. This answers Question 4 on printed p. 157 of [Erdős–Révész 1984, *On the favourite points of a random walk*](https://www.renyi.hu/~p_erdos/1984-13.pdf#page=6), also [Shi–Tóth, §3.3](https://arxiv.org/pdf/math/0006173#page=7). If \(\nu_k\) is the \(k\)-th time with two or more favourites, it says \(\nu_k/k\to\infty\).

The same argument also gives
\[
 \big|\bigcup_{k=0}^n K_k\big|=O\big(n^{1/4}(\log n)^{5/2+\eta}\big)
       \quad\text{a.s. for all }\eta>0                              \tag{2}
\]
(with the harmless convention \(K_0=\{0\}\) when the starting visit is excluded). This is only a power bound, not the polylogarithmic conjecture in Shi–Tóth §3.6.

## 1. Conditional fair swaps and typical frequent labels

For either \(p\in\{0,1\}\), split the increments into consecutive disjoint two-step blocks starting from times \(p,p+2,\ldots\) and finishing no later than \(n\), with at most one unmatched step at each end. Expose both boundary steps when present, and for each block expose the **unordered pair** of its two increments. All block start/end positions are known from these labels and the boundary steps. Conditional on the exposed information \(\mathcal F_p\), orders in distinct-label pairs are independent fair coins, and equal-label orders are deterministic. If a batch consists of all occurrences of the same distinct pair-label \(\{d,e\}\) at the same start \(z\), then varying its orientations changes only the middle positions of those blocks, each either \(z+d\) or \(z+e\). No other position is changed, including the final position \(S_n\).

Let \(W_n=\max_{j\le n}|S_j|\) and, for this exposure, let \(R_p=1+\max\{\text{absolute exposed positions}\}+\max_{j\le n}|S_j-S_{j-1}|\). It is measurable under \(\mathcal F_p\), bounds the magnitude of all positions for all choices of orientations, and satisfies \(R_p\le1+3W_n\) for the actual path. Doob's \(L^2\) maximal inequality gives \(\mathbb E W_n^2=O(n)\). In particular the probability that either \(R_p\) exceeds \(n^{7/8}\) is \(O(n^{-3/4})\).

Fix a finite set \(D_0\) of positive-mass increment values whose combined probability is at least \(9/10\). For each \(d\in D_0\), fix \(e(d)\ne d\) in the support. Put \(\beta=\min_{d\in D_0}2\Pr(X=d)\Pr(X=e(d))>0\). The following two simultaneous properties fail with probability at most \(C n^2e^{-c n^{1/8}}\), for any fixed sufficiently small positive constant in the cutoff \(H_0=c_0 n^{1/8}\):
* In the forward blocks, for either parity, every start site used at least \(H_0\) times has a batch of label \(\{d,e(d)\}\) of size at least \(\beta/2\) times its start count, for every \(d\in D_0\).
* In the reversed walk \(\bar S_j=S_n-S_{n-j}\), for each temporal parity and each site used at least \(H_0\) times as starting point of a step of that parity, at least \(3/4\) of those outgoing increments belong to \(D_0\).

Here is a precise way to justify the uniform claims despite the random locations and counts. The block-start walk advances by the sum of an unordered pair of i.i.d. increments, with independent labels from one block to the next. Hence it can be constructed by taking the next unused independent label from a stack at its current start. Assign a fresh independent infinite stack at the first encounter of each start, indexed by order of encounter; no outcome from it has been used prior to that encounter. At most \(n+1\) stacks can be encountered. A deterministic prefix of length \(h\) of any one stack has i.i.d. pair labels, each target label of probability at least \(\beta\). Chernoff bounds followed by the union bound over the first \(n+1\) stacks, \(H_0\le h\le n+1\), and the fixed finite number of labels prove the forward claim. For the reversed walk, whose increments are simply the originals in reverse order and hence i.i.d., generate next increments from stacks indexed by (current site, current temporal parity); use the same argument for the indicators of membership in \(D_0\). The two constructions are marginal arguments for their respective bounds, not an independence assertion between them.

On the simultaneous good events, for every favourite \(x\) at time \(n\), one of the two parities yields a useful batch:
\[
 \text{for some }p,\text{ the largest batch of label }\{d,e(d)\}
 \text{ at }z=x-d,\ d\in D_0,\text{ has size }m\ge c_1 n/(R_p+1).      \tag{3}
\]
Indeed, one midpoint parity accounts for at least \(L_n(x)/2-2\) visits at \(x\) inside complete blocks. The corresponding visits at \(S_n-x\) in the reversed walk include all departures of the corresponding time parity there except at most two boundary visits. Since \(L_n(x)=M_n\ge n/(2R_p+1)\) and both \(R_p\le n^{7/8}\), the midpoint count is \(\gg n^{1/8}\), so the reversed stack property applies. At least half the midpoint visits have a preceding increment in \(D_0\) in forward time. Some \(d\in D_0\) therefore accounts for a fixed positive fraction of them. The start \(z=x-d\) is used at least that often, so the forward stack property yields (3). The constants \(c_0,c_1>0\) can be taken sufficiently small depending only on the increment law. This argument also works when visits at time zero are not counted.

## 2. Transfer a tied win to a strict win

Fix \(p\) and its exposure. Consider each site \(x\) for which the largest batch in (3) satisfies the displayed bound, choosing ties in the batch choice deterministically from the exposure. With \(R_p\le n^{7/8}\), the chosen size satisfies \(m\gg n^{1/8}\). The number of these candidate sites is at most \((n+1)|D_0|\) since each is \(z+d\) for an exposed start and a \(d\in D_0\). Fix the order coins of all other blocks. Then the only varying local times are
\[
                L_n(x)=a+B,\quad L_n(y)=b_0-B,\qquad
                      B\sim\operatorname{Bin}(m,1/2),\quad y=z+e(d)\ne x .
\]
This identity is for the full local-time profile, including visits at both time parities. If \(x\) is a tied maximizer at some value \(B=b\), then every \(B>b\) makes \(x\) the unique maximizer. In particular there is at most one tied-maximizer value for this batch.

Here is the binomial comparison used at that value. Put \(\ell=\log(n+2)\). If \(|b-m/2|\le\sqrt{10m\ell}\) and \(m\gg n^{1/8}\), then
\[
     \Pr(B=b)\le C\sqrt{\ell/m}\ \Pr(B>b).                              \tag{4}
\]
Indeed, for \(1\le j\le \lfloor\sqrt{m/\ell}\rfloor\), each ratio of successive masses from \(b\) through \(b+j\) is \((m-k)/(k+1)\ge1-C\sqrt{\ell/m}\). These indices all lie in \([m/4,3m/4]\) for large \(n\); the product of those ratios is bounded below by an absolute positive constant for the entire indicated range. Summing \(j\) proves (4). Outside the central interval the probability of the whole binomial tail on the two sides is \(O((n+2)^{-20})\), by Hoeffding.

Thus conditional on \(\mathcal F_p\), a candidate site's tied-win probability is at most \(C\sqrt{\ell(R_p+1)/n}\) times its strict-win probability plus \(O((n+2)^{-20})\). Sum over the candidates: **the strict-win events are disjoint**, even though each site's comparison uses a different batch. This is valid since each conditional comparison is integrated over the unexposed orientations of all other batches before summing. The resulting conditional bound that some candidate is tied is
\[
              C\sqrt{\ell(R_p+1)/n}+O((n+2)^{-19}).                    \tag{5}
\]
The good stack events in §1 are used only to ensure coverage (3) in the actual walk; they are not imposed in this conditioning or the comparison. Integrating (5), using \(R_p\le1+3W_n\) and \(\mathbb E\sqrt{R_p+1}=O(n^{1/4})\), and adding the exceptional probabilities from §1 proves the probability bound of (1). Summation gives \(\mathbb E\kappa_n=O(n^{3/4}\sqrt{\log(n+2)})\). Apply Markov and Borel–Cantelli at \(n=2^j\) with an extra \(j^{1+\eta}\), then monotonicity between these times, to get its almost-sure bound. The assertion for every \(\eta>0\) follows by countable smaller rational choices.

## 3. Distinct favourites: a partial bound

Let \(J_k\) be the event \(S_k\in K_k\) and \(|K_k|\ge2\). Apart from the initial favourite and, if time zero is excluded, the possible new favourite at time one, every first appearance of a new favourite occurs at such a step: a single unit increment of one site's local time cannot overtake the previous maximum unless that site was already a favourite. Also, the event \(U_k\) that \(S_k\) is the **unique** favourite at time \(k\) occurs exactly when \(M_k-M_{k-1}=1\).

Repeat the comparison in §2 only for the target \(x=S_k\), a known site under either exposure (all boundary steps are exposed and all whole block displacements are fixed). Use both parities for coverage as before. No summation over \(x\) is required. Since \(R_p\le1+3W_k\), it yields
\[
 \Pr(J_k)\le C\sqrt{\frac{\log(k+2)}{k}}\,
    \mathbb E\big[(W_k+1)^{1/2}(M_k-M_{k-1})\big]+O(k^{-3/4}).           \tag{6}
\]
This uses precisely the same good-event exception and the same binomial tails; it does not condition on the endpoint being a winner.

For clarity, \(\mathbb E M_n^2=O(n(\log(n+2))^2)\) has an elementary proof. The nondegenerate integer increment law has two distinct atoms \(a,b\) of positive probabilities \(p_a,p_b\), so its characteristic function satisfies
\(|\varphi(t)|^2\le1-4p_ap_b\sin^2((b-a)t/2)\).
Fourier inversion yields \(\sup_x\Pr(S_j=x)=O((j+1)^{-1/2})\) by integrating its Gaussian bound near the finitely many zeros of this sine. Hence the expected number of visits to a prescribed site by time \(n\) from any starting site is at most \(C\sqrt n\). Successively stop upon accumulating \(\lceil4C\sqrt n\rceil\) more visits to that site. By the strong Markov property each such extra block has conditional probability at most \(1/4\) before time \(n\). This exponential block-tail applies also conditional on a site's first discovery time. Union-bound over the at most \(n+1\) successive discovered sites and integrate the resulting tail to obtain \(\mathbb E M_n^2=O(n(\log(n+2))^2)\).

Sum (6) on a dyadic block \(N\le k<2N\) and use nonnegative increments of \(M_k\). The main sum is at most
\[
 C\sqrt{\log(2N+2)/N}\,
        \mathbb E[(W_{2N}+1)^{1/2}M_{2N}]
 \le C N^{1/4}(\log(2N+2))^{3/2},
\]
by Cauchy–Schwarz, Doob's bound, and the maximum-local-time second moment. The exceptional sum is \(O(N^{1/4})\). Sum over blocks, and use that the distinct-favourite count is at most two plus \(\sum_{k\le n}1_{J_k}\). This bounds its expectation by \(C n^{1/4}(\log(n+2))^{3/2}\). Markov on dyadic times, Borel–Cantelli, and monotonicity prove (2).

## Prior and scope

The historical one-dimensional tie-frequency question is exactly Erdős–Révész Question 4, not their Question 3 about occurrence of three simultaneous favourites. Tóth's 2001 bound on four or more and Ding–Shen's 2018 three-favourite result concern that other question. The planar problem about the number of sites that have ever been favourites (Erdős Problems #1166) is different again; the 2D logarithmic upper bound there relies on the much smaller maximal local time and gives no statement here. The method has a precedent in the local-time resampling of two-step excursions in [Hao–Li–Okada–Zheng, §§1 and 4.2](https://arxiv.org/abs/2409.00995), used for different favourite-site count questions in dimension two. Here the unordered pair exposure handles arbitrary i.i.d. increment laws at deterministic times, and the sum over disjoint strict-winner events is used to control ordinary-time ties. The proof of (1) needs no Ray–Knight theorem, Brownian favourite-position uniqueness, or at-most-three-favourites input. Searches for a prior solution of the tie-density question and for the unordered-block strict-winner comparison did not identify one; priority remains subject to independent review.
