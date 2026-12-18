# Maximal stability of FIFO and item-uniform Random in the paired bipartite matching model

**Theorem.** In the buffer-first bipartite matching model of Bušić, Gupta and Mairesse, let the graph be any finite connected bipartite graph with nonempty class sets \(C,S\), and let the sequence of arrival pairs be i.i.d. with **any** joint law \(\mu\) on \(C\times S\) having full marginals \(\alpha,\beta\). For each of **FIFO** and **Random** (uniform among compatible waiting *items*, not classes), the chain is stable in their sense if and only if the strict Hall inequalities
\[
 \alpha(U)<\beta(N(U))\quad(\varnothing\ne U\subsetneq C),\qquad
 \beta(V)<\alpha(N(V))\quad(\varnothing\ne V\subsetneq S)
 \tag{1}
\]
hold. Under (1), all initial states reach the empty buffer in finite expected time, and the unique stationary buffer size has a finite positive exponential moment.

This answers their conjecture for both policies: see [published paper, §1 and §7.1, pp. 353 and 378](https://doi.org/10.1239/aap/1370870122), [exact conclusion, PDF p. 28](https://storage.googleapis.com/lacuna-pdfs-lunar-airport-385023/pdfs/f4/12/f4123325c014b68003d38a8f25ff75e04c829b588c622245c851aa15a91c76a9.pdf#page=28) and [2010 preprint, Conclusion](https://arxiv.org/pdf/1003.3477#page=24). The established FIFO result of [Adan–Weiss, 2012](https://doi.org/10.1287/opre.1110.1027) uses product input. Here the pair at a single time may have arbitrary dependence and arbitrary support subject to the marginal assumptions. We prove stability, not a product form under dependent pairs.

## 1. Model and the active-support fluid identity

After each time step the two buffers have equal sizes, and no compatible pair remains. Each new item must match a compatible waiting item if one is available. The two new items can match each other only if neither has a waiting match. Otherwise any unmatched new items enter the buffer. In FIFO, the match is with the oldest compatible waiting item, taking the given order for items of the initial state. For Random, conditional on the past and the new pair, each choice is uniform among the corresponding compatible waiting items. The two choices involve disjoint sides. The fluid and tail estimates use only these conditional marginals. For the claims about the Markov chain and its stationary distribution, use standard independent draws or a fixed state-based joint coupling with those marginals. The count-vector state is then Markov for Random, and the ordered pair of words is Markov for FIFO.

Use \(X_i(k)\) and \(Y_j(k)\) for the waiting counts after slot \(k\), \(L(k)=\sum_iX_i(k)=\sum_jY_j(k)\). Each coordinate and \(L\) changes by at most one per slot. Take arbitrary initial states of length \(r\to\infty\) and scale both time and counts by \(r\); interpolate linearly between grid points. On any fixed finite horizon the scaled paths are equi-Lipschitz and bounded, hence have uniformly converging subsequences. Let \(x,y,l\) denote the limits. They satisfy \(l=\sum x_i=\sum y_j\), \(l(0)=1\), and \(x_iy_j=0\) for \((i,j)\in E\). This last condition holds at all grid points and passes to the limit. Let all cumulative type-arrival counts differ from their marginal means by \(o(r)\), uniformly throughout that horizon.

For Random we add one pathwise hypothesis supplied by its bounded martingales. For each \(U\subset C\), let \(D_U(k)\) count the slots up to \(k\) in which a server in \(N(U)\) arrives but does **not** match an already waiting customer in \(U\). Let \(p_U(k)\) be the conditional probability of the slot's indicator given the pre-slot history, and assume that
\[
 \sup_{k\le Tr}\left|D_U(k)-\sum_{a=1}^k p_U(a)\right|=o(r)
 \tag{2}
\]
for all \(U\). No extra hypothesis (2) is needed for FIFO. The interval estimates below are deterministic for any sequence of paths with these discrepancies.

Fix \(t\in(0,T)\) with \(l(t)>0\) at which all the fluid coordinates are differentiable, and put \(U=\{i:x_i(t)>0\}\). It is nonempty and proper: if \(U=C\), no server has positive fluid count, since each server class has a neighbor, contradicting \(l(t)>0\). For sufficiently small fixed \(h>0\), all classes in \(U\) have strictly positive counts throughout the discrete time interval corresponding to \([t,t+h]\), for all large \(r\); indeed, writing \(d=\min_{i\in U}x_i(t)>0\), their counts are at least \(dr/2\). Each incoming customer in \(U\) now enters its buffer: it cannot match a waiting server by compatibility-free buffers, and it cannot match the simultaneously arriving server because every server compatible with it is already compatible with a waiting customer of that very class. Every departure of a waiting \(U\)-customer uses an incoming \(N(U)\)-server. Thus the exact prelimit balance across this interval, up to rounding endpoints to slots, is
\[
 \Delta X(U)=\Delta A_C(U)-\Delta A_S(N(U))+\Delta D_U .
 \tag{3}
\]
The first two terms divided by \(r\) tend to \(h[\alpha(U)-\beta(N(U))]\). We show that the last is \(o(h)\) in the order \(r\to\infty\), then \(h\downarrow0\).

* **Random.** For a server in \(N(U)\) the denominator for uniform choice of waiting customers is at least \(dr/2\). The number of waiting customers outside \(U\) is at most \(r|C|(h+o(1))\), by uniform convergence and the Lipschitz bound on the zero-at-\(t\) fluid coordinates. Even conditional on the full arrival pair, the probability of the miss is therefore at most \(2|C|(h+o(1))/d\); this bound also controls \(p_U\) before the pair is revealed. The compensation error over the interval is \(o(r)\) by (2). It follows that
\[
 0\le\limsup_{r\to\infty}\Delta D_U/r\le 2|C|h^2/d .
\]
This is precisely where uniformity over items, rather than over nonempty classes, is used.

* **FIFO.** Choose \(a>0\) with \(4a<\min(t,d)\) and let \(\alpha_*=\min_i\alpha_i>0\). On a sufficiently short interval \([t,t+h]\), each \(U\) coordinate exceeds \(2a\), and each coordinate outside \(U\) is below \(\alpha_*a/4\). Consequently for large \(r\) each \(U\)-class has a waiting customer older than \(ar\) slots: there are too many customers there to have all arrived in the last \(ar\) slots. Initial customers are counted as older than all positive-slot arrivals and need no actual negative arrival history. On the other hand a customer of class \(i\notin U\) older than \(ar\) slots is impossible. If it were present, **every** class-\(i\) arrival in the preceding \(\lfloor ar/2\rfloor\) slots would still be present. While that older customer waits there is no compatible old server, and a new compatible server cannot take a newer class-\(i\) customer ahead of it. This argument prevents both instant and later matches of the younger customers. The arrivals in that interval number \(\alpha_i ar/2+o(r)\), uniformly in its location by the cumulative-arrival hypothesis, contradicting \(X_i/r\le\alpha_*a/4+o(1)\). The interval stays after time 0. Thus every \(N(U)\)-server in \([t,t+h]\) selects a \(U\)-customer, for all large \(r\). Here \(\Delta D_U=0\).

A nonnegative differentiable fluid coordinate equal to zero at the interior time \(t\) has derivative zero. Dividing (3) by \(rh\) and passing to the indicated limits therefore gives the same identity for both policies:
\[
 l'(t)=\alpha(\{i:x_i(t)>0\})-\beta(N(\{i:x_i(t)>0\}))
 \qquad\text{for a.e. }t\text{ with }l(t)>0 .
 \tag{4}
\]
In particular no characterization of the class-by-class fluid trajectory or joint customer/server arrival law is needed.

## 2. Uniform drain and recurrence

The complete bipartite case has only the empty state and (1) holds. Otherwise both class sets have at least two elements. Let \(\delta>0\) be the minimum of the customer-side gaps in (1). By (4), \(l'\le-\delta\) almost everywhere on its positive set; on each component of that open set integrate the inequality. A component cannot start at a zero of \(l\), and hence \(l(t)=0\) for \(t\ge1/\delta\). Fix \(T>1/\delta+1\).

For every sufficiently large \(r\) there is a **fixed** \(\varepsilon>0\) such that if the maximum cumulative discrepancies in §1 (including (2) only for Random) are at most \(\varepsilon r\) through \(\lfloor Tr\rfloor\), then \(L(\lfloor Tr\rfloor)\le r/2\). Otherwise one can take a countersequence with \(r\to\infty,\ \varepsilon\downarrow0\); extending each scaled path constantly for the final partial slot gives a uniformly convergent subsequence, to which (4) applies and contradicts \(l(T)=0\). Threshold \(\varepsilon\) and large-size cutoff are independent of the initial ordered words or counts. For i.i.d. arrivals, each centered cumulative marginal arrival count is a martingale with bounded increments. For Random so is the difference in (2), and the same increment bound holds for all states. A maximal Azuma inequality and a union bound over finitely many types and subsets give constants \(c,C_0>0\) such that
\[
 \sup_{\operatorname{length}(z)=r}
 \Pr_z\{L(\lfloor Tr\rfloor)>r/2\}\ \le\ C_0e^{-cr}.
 \tag{5}
\]

For clarity we derive the recurrence implication directly. On a block of \(\lfloor Tr\rfloor\) slots started at size \(r\), the size never exceeds \((1+T)r\). Choose \(b>0\) small enough that \(b(1+T)<c/2\). Increasing a fixed cutoff \(R\) if necessary, (5) gives for \(r>R\)
\[
 \mathbb E_z[e^{bL(\lfloor Tr\rfloor)}]\le
 e^{br/2}+C_0 e^{-(c-b(1+T))r}\le \tfrac12 e^{br}.
 \tag{6}
\]
Iterate these blocks at stopping times, choosing the next block length from the current size, and stop when an observed state first has size \(\le R\). For the surviving sampled paths the expected weight \(e^{bL}\) decreases by a factor \(1/2\) per block. In particular the expected sum of the starting weights before stopping is at most \(2e^{bL(0)}\). The whole reward on a block is
\[
 \sum_{\text{slots in block}} e^{b' L(k)}\le
 Tr\,e^{b'(1+T)r}\le C_1 e^{br},\qquad b'=b/[2(1+T)] .
\]
Thus both the expected time and the expected reward to the finite set \(\{L\le R\}\) are finite, uniformly for initial sizes in any fixed bounded range.

Here is the accessibility argument of BGM Theorems 4.2–4.3 in the present notation. Make compatibility edges point from customer to server and the support of \(\mu\) point from server to customer. A nonempty proper set \(U\cup V\) with no outgoing arc would obey \(N(U)\subset V\) and \(\beta(V)=\mu(U\times V)\le\alpha(U)\), contrary to (1) for nonempty proper \(U\). If \(U=\varnothing\) positive server marginals forbid \(V\ne\varnothing\); if \(U=C\) then \(N(C)=S\) forces \(V=S\). The directed graph is therefore strongly connected.

From any nonempty buffer take a shortest directed path from a server compatible with a waiting customer to a customer compatible with a waiting server, writing it \(s_1,c_1,\ldots,s_m,c_m\). Every intermediate \(c_j\) is incompatible with all initially waiting servers by shortestness. Present successively the positive-probability pairs \((c_1,s_1),\ldots,(c_m,s_m)\). On each intermediate step its server matches a waiting customer (for \(j>1\) it is adjacent to the previous new customer, still waiting); the new customer remains in the buffer. Neither old servers nor the length change on these steps. On the last step both new items have waiting matches and the length drops by one. No prescribed between-item tie outcome is needed. Iterating establishes positive-probability access to empty from every state.

There are finitely many states of size at most \(R\) even for the ordered chain. From each, the chance to hit empty within some common finite number \(K\) of slots is at least \(\eta>0\). If a trial fails, size at its end is bounded by \(R+K\); the expected reward to return to size \(\le R\) is uniformly finite by (6). Thus the trials have geometrically bounded survival probabilities and uniformly bounded expected reward per attempt. From empty, take the first step and apply the same argument to its state, of size at most one. The empty-to-empty return cycle has finite expected length and finite expected total \(e^{b'L}\) reward. The states accessible from empty form the only closed communicating class, and empty is positive recurrent. The regenerative distribution is unique and attractive in Cesàro average from every state, and its exponential moment follows by dividing the expected cycle reward by the expected cycle length. No aperiodicity is required for the definition of stability.

## 3. Why strict, and exact prior boundary

For any nonempty proper \(U\subset C\), queue conservation for any policy gives
\[
 X(U;k)\ge X(U;0)+A_C(U;k)-A_S(N(U);k)-Y(N(U);0).
\]
Compatibility-free initial buffers imply \(Y(N(U);0)=0\) whenever \(X(U;0)>0\); it is also zero from empty. A negative Hall gap gives linear escape by the SLLN. At equality, increments of the arrival difference are i.i.d., centered and bounded. If their variance is positive, the CLT lower bound for large positive counts persists in every fixed tail as \(k\to\infty\), precluding Cesàro tightness from empty. If the variance is zero the difference vanishes identically. Then \(V=S\setminus N(U)\) is nonempty by full marginals and \(U\times V\) has no edge. Start with \(M\) customers of any one type in \(U\), and \(M\) servers of any one type in \(V\). The U-count stays at least \(M\) forever, for every \(M\), contradicting existence of a common Cesàro limit from all states. In the case of a violation on the server side use the symmetric argument. This is BGM's necessity (Lemma 3.2 in the preprint); including it makes clear why even degenerate correlated equalities do not yield stability in their all-initial-states sense.

Closest scope checks: [Adan–Bušić–Mairesse–Weiss, 2018](https://arxiv.org/abs/1507.05939) treats independent streams and gives stronger exact stationary information there. [Moyal–Bušić–Mairesse, 2018, Proposition 12](https://arxiv.org/pdf/1803.02788#page=22) lists independent-stream FCFS or stronger conditions for the extended paired model; their later [sub-additivity paper](https://arxiv.org/abs/2305.00187) addresses coupling given stability principally in the one-arrival general model. The [2024 Bušić habilitation, Chapters 3–4](https://www.di.ens.fr/~busic/HDR/Memoire_HDR.pdf#page=43) and [2026 threshold-policy paper, §2](https://link.springer.com/article/10.1007/s11134-026-10004-7) distinguish the product-stream FIFO stability theory and the old full paired Match-the-Longest theorem; I did not locate an exact full paired FIFO or item-uniform Random result in these sources or targeted subsequent searches. The [Moyal–Perry, 2017, unstable Uniform policy](https://users.iems.northwestern.edu/~perry/Matching_AAP.pdf#page=40) chooses uniformly among compatible nonempty **classes** in a different one-arrival model. Its counterexamples are not a contradiction. All results here concern the original finite-class buffer-first paired model; no claim of recurrence of other greedy policies or of a product form, nor of stability for correlated dependence across time.
