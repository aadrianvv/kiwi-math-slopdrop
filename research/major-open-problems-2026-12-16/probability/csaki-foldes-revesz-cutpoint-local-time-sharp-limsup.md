# Local time at cutpoints of an asymptotically fair birth–death walk

**Research draft; 19 December 2026.** This answers the final question in §5 of Csáki–Földes–Révész, *On the number of cutpoints of the transient nearest neighbor random walk on the line* ([2008 arXiv, §5(4), PDF p. 16](https://arxiv.org/pdf/0810.3123v2#page=16); [Földes's author copy, §5(6), PDF p. 16](https://www.math.csi.cuny.edu/~foldes/pdf/%20Cutpoints.pdf#page=16); [J. Theor. Probab. 23 (2010), 624–638](https://doi.org/10.1007/s10959-008-0204-4)) for the hypotheses below. Their Theorem B on arXiv, called the local-time Theorem A in the author copy, concerns unrestricted sites. At ordinary cutpoints there is instead an exact double-logarithmic scale. [Hua-Ming Wang and Lingyun Wang, SPA 181 (2025), 104550](https://doi.org/10.1016/j.spa.2024.104550) generalizes the occurrence criteria to fixed local-time/upcrossing marks and weak cutpoints; that is distinct from the growing local-time threshold here. The dyadic last-cutpoint first-moment estimate is from Csáki–Földes–Révész §3. What is added is a lower-tail estimate for the whole backward group and a reverse conditional marking argument.

All logarithms are natural. Let \(X\) be a transient nearest-neighbor walk on the nonnegative integers started at \(0\), reflected at \(0\), and with right probability \(p_i\in[1/2,1)\) at \(i\ge1\) (the original paper writes this probability as \(1/2+p_i\)). Write \(q_i=1-p_i\) and
\[
D(i,j)=\sum_{k=i}^{j-1}\prod_{\ell=i+1}^{k}(q_\ell/p_\ell),\qquad D(i)=D(i,\infty).
\]
An ordinary cutpoint is a site \(i\) at which the edge from \(i\) to \(i+1\) is upcrossed exactly once. Write \(\mathcal C\) for the set of these sites, and \(\xi(i)\) for the total number of visits to \(i\) over all times. This is not the weak-cutpoint notion and does not require \(\xi(i)=1\).

**Theorem.** Suppose \(p_i\to 1/2\) and \(D(i)\ge c i\) eventually for some \(c>0\). Almost surely on the event \(\{|\mathcal C|=\infty\}\),
\[
\limsup_{\substack{i\to\infty\\i\in\mathcal C}}\frac{\xi(i)}{\log\log i}
=\frac{1}{\log 2}. \tag{1}
\]
In particular that event has probability one in the original §5 Example 1, \(p_i=1/2+B/(4i)\) eventually with \(B>1\), where \(D(i)\sim i/(B-1)\) and the original paper proves infinitely many strong cutpoints. It also has probability one for \(p_i=1/2+\frac14(1/i+1/[i(\log\log i)^\beta])\) eventually, \(0<\beta\le1\), by [the earlier Hua-Ming Wang arXiv version, Lemma 1 and Corollary 1, taking \(a=1\)](https://arxiv.org/pdf/2306.14376#page=5), with \(D(i)\sim i(\log\log i)^\beta\). Finite initial changes in the allowed range do not affect these examples: once the first hit of a sufficiently large site has occurred, the first-hit segment minima tested at higher cutpoints depend only on transitions above that site. No universal double-logarithmic law is asserted when the lower bound on \(D\) is dropped.

## 1. Independent segments, reverse conditional marking and the upper bound

Let \(T_i\) be the first hit of \(i\). These times are finite almost surely: transience and nearest-neighbor motion imply escape to \(+\infty\). The stopped first-hit paths \(Q_i=(X_{T_i},\ldots,X_{T_{i+1}})\) are independent by strong Markov at the \(T_i\), with nonrandom common endpoints between adjacent segments. Let \(C_i=\{i\in\mathcal C\}\). Then \(C_i\) is precisely the event that the segments \(Q_j\), \(j>i\), all stay strictly above \(i\). The one-dimensional hitting probability, obtained by solving the difference equation or by the original paper's preliminary lemma, gives
\[
\mathbb P(C_i)=\mathbb P_{i+1}(T_i=\infty)=\frac{1}{D(i)},\qquad
\mathbb P_{i+1}(T_j<T_i)=\frac1{D(i,j)} \quad(j>i).
\]
Starting from the first hit of \(i\), each departure left returns to \(i\) before the path can get to \(i+1\); the number \(V_i\) of visits to \(i\) in \(Q_i\) before \(T_{i+1}\) satisfies \(\mathbb P(V_i\ge u)=q_i^{u-1}\) for integers \(u\ge1\). On \(C_i\), \(\xi(i)=V_i\).

For any deterministic integers \(u_i\ge1\), set \(E_i=C_i\cap\{V_i\ge u_i\}\), \(\mathcal F_i=\sigma(Q_j:j\ge i)\), and \(A_i={\bf1}_{C_i}q_i^{u_i-1}\). Then \(E_i\in\mathcal F_i\) and \(\mathbb P(E_i\mid\mathcal F_{i+1})=A_i\). It follows almost surely that
\[
\{E_i\ \mathrm{i.o.}\}=\left\{\sum_i A_i=\infty\right\}. \tag{2}
\]
For completeness, write \(c_0=1-e^{-1}\). On any finite range \(m,\ldots,n\), conditioning first at \(\mathcal F_{m+1}\) and iterating gives
\[
\mathbb E\exp\!\left(-\sum_{i=m}^n{\bf1}_{E_i}+c_0\sum_{i=m}^n A_i\right)\le1
\]
since \(e^{c_0 A_i}(1-c_0 A_i)\le1\). If there are no successes after \(m\) but \(\sum A_i=\infty\), then for every \(t\) eventually there are no successes through \(n\) and the partial hazard is at least \(t\). This has probability at most \(e^{-c_0t}\), first by the displayed inequality and then by the liminf inequality for probabilities. Let \(t\to\infty\) and take the union over \(m\). For the converse use the analogous inequality with exponent \(\sum{\bf1}_{E_i}-(e-1)\sum A_i\): on total hazard at most \(h\) and infinitely many successes, eventually the finite count exceeds each \(k\), whereas the probability of the corresponding finite event is at most \(e^{-k+(e-1)h}\). This proves (2). In particular, (2) uses future sigma-fields, not an independence assertion after conditioning on the entire cut set.

If \(u_i=\lceil(1+\varepsilon)\log\log i/\log 2\rceil\) for large \(i\), then \(D(i)\ge c i\) and \(q_i\le1/2\) give \(\mathbb P(E_i)\le C/[i(\log i)^{1+\varepsilon}]\). The first Borel–Cantelli lemma proves the upper bound in (1).

## 2. A nonempty large block contains many backward cutpoints

Let \(I_k=[2^k,2^{k+1})\cap\mathbb Z\), \(J_k=[2^{k-1},2^{k+1})\cap\mathbb Z\), and \(B_k=\{\mathcal C\cap I_k\ne\varnothing\}\). On \(B_k\) let \(r\) be the rightmost cutpoint in \(I_k\). For each possible value \(r\), the event \(\{r\text{ is this rightmost cutpoint}\}\) is \(\mathcal F_{r+1}\)-measurable. Conditional on it, all \(Q_j\), \(j\le r\), retain their original independent laws. For \(i<r\), being a cutpoint then amounts to all \(Q_j\), \(i<j\le r\), avoiding \(i\). Concatenating this finite portion gives its probability exactly \(1/D(i,r+1)\), at least \(1/(r+1-i)\) because \(q_\ell/p_\ell\le1\). Summing over \(r-2^{k-1}\le i<r\) gives conditional expected count at least \(c'k\); the unconditional expected count in \(J_k\) is \(O(1)\), by \(D(i)\ge c i\). Thus
\[
\mathbb P(B_k)\le C/k. \tag{3}
\]

Conditional on the rightmost cutpoint \(r\), the indicators of earlier cuts in this same interval can be coupled to dominate the indicators in a fair full-line reference process with right endpoint \(r+1\). Indeed, for each \(j\le r\) and \(0\le i<j\), the minimum of \(Q_j\) exceeds \(i\) with probability
\[
\mathbb P_j(T_{j+1}<T_i)\ge \frac{j-i}{j+1-i}.
\]
For example, the scale-function increments \(\prod_{\ell=i+1}^{h}(q_\ell/p_\ell)\), \(h=i,\ldots,j\), are nonincreasing, so the ratio of the first \(j-i\) terms to all \(j+1-i\) terms is at least the ratio of the lengths. The right side is the probability for a fair full-line first-hit segment. For lower thresholds the reflected segment automatically stays nonnegative; thresholds \(\ge j\) are impossible for both minima. Couple by independent uniforms for each segment minimum. The earlier cut indicators, as conjunctions of increasing minimum tests, are then ordered simultaneously.

Here is the reference process and its lower-tail bound. For each integer \(j\le r\), independently take a full-line fair walk segment from \(j\) up to its first hit of \(j+1\). Count \(r\) as a reference cut (distance zero) and test \(i=r-1,r-2,\ldots\) using only segments \(i<j\le r\). The reference cut distances form a renewal process. To see regeneration, expose the minima in descending order, adding \(Q_{i+1}\) when testing \(i\). At the first successful test, all the previously read minima exceed \(i\), so they are irrelevant to every later test at a lower site. The unread minima remain independent conditionally on the finite stopped history; this follows by partitioning according to the first successful test index. Translation invariance restarts the same test. This argument initially permits a defective waiting time \(H\); repeated waits are independent copies until any infinite value. By fair gambler's ruin, the probability of a reference cut at distance \(h\) is \(u_h=1/(h+1)\) also for \(h=0\). Therefore with \(F(s)=\mathbb E[s^H{\bf1}_{H<\infty}]\), \(0<s<1\), the renewal identity gives
\[
\sum_{h\ge0}u_hs^h=-\frac{\log(1-s)}s=\frac1{1-F(s)}.
\]
Letting \(s\uparrow1\) proves \(H<\infty\) almost surely. Also,
\[
(1-s)\sum_{j\ge0}\mathbb P(H>j)s^j=1-F(s)=\frac{s}{\log(1/(1-s))}.
\]
Taking \(s=1-1/m\) and restricting the sum to \(j\le m\) yields \(\mathbb P(H>m)\le C/\log m\) for integers \(m\ge2\).

Let \(h_k=\lceil k^{1-\varepsilon}\rceil\), \(0<\varepsilon<1\). If each of the first \(h_k\) reference waits is at most \(2^{k-1}/h_k\), their total is at most \(2^{k-1}\), so there are at least \(h_k\) positive reference cut distances within that bound. The complementary probability is at most \(C h_k/k=O(k^{-\varepsilon})\) by the tail estimate and a union bound. The conditional coupling implies the same estimate, uniformly in the chosen rightmost \(r\), for the probability of having fewer than \(h_k\) actual cuts in \([r-2^{k-1},r)\). Combining with (3), the unconditional probability of \(B_k\) and this shortage is \(O(k^{-1-\varepsilon})\). By Borel–Cantelli, on every sufficiently large occupied block \(I_k\) the enlarged block \(J_k\) contains at least \(h_k\) cutpoints.

## 3. Lower bound

Fix \(0<\delta<1\) and take \(u_i=\lfloor(1-\delta)\log\log i/\log2\rfloor\) clipped below at 1. Since \(q_i\to1/2\), for all large \(i\) the deterministic mark probability satisfies \(q_i^{u_i-1}\ge c(\log i)^{-(1-\delta/2)}\). On \(\{|\mathcal C|=\infty\}\) there are arbitrarily large occupied \(I_k\), and for each sufficiently large such \(k\) the weight \(\sum_{i\in J_k}A_i\) is at least \(c k^{\delta/2-\varepsilon}\). Choose \(0<\varepsilon<\delta/2\). The weights on these individual intervals are unbounded, hence the total hazard in (2) is infinite; disjointness of the \(J_k\)'s is not needed. Formula (2) gives infinitely many cutpoints at the lower threshold. Intersecting over a countable sequence \(\delta\downarrow0\) proves (1).
