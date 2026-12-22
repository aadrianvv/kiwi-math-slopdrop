# Sharp universal \(k\)-cover loss, with its quota dependence

This sharpens the [sticky-cycle counterexample to Chan–Ding–Li](chan-ding-li-nonreversible-k-cover-conjecture-counterexample.md). [Chan–Ding–Li, ALT 2021, §5, p. 17](https://proceedings.mlr.press/v132/chan21a/chan21a.pdf#page=17) conjectured no loss for arbitrary irreducible chains, and gave a general logarithmic upper bound in Theorem 22. The sticky cycle disproves their conjecture. Here we determine the optimal loss up to absolute constants, simultaneously in the number of states and in the quota relative to the ordinary cover time. The key is to use cover rounds and root-local-time rounds for different states, rather than union-bounding \(k\)-hitting times at one scale. This is not a new claim about the already known ordinary-cover generic-chaining theorem of [Lehec](https://doi.org/10.1239/jap/1395771427).

For an irreducible \(n\)-state discrete chain, \(n\ge2\), let \(T=t_{\mathrm{cov}}\), \(\pi_*=\min_i\pi_i\), and \(t_k=t_{\mathrm{cov}}^{(k)}\), with the time-zero observation counted. Let
\[
            \chi=\frac{k}{\pi_*T},\qquad L=\log(2n),\qquad
            Q(n,k,\chi)=\min\left\{k,\ 1+\chi+\frac{L}{\log(2+L/\chi)}\right\}.
\]
There are absolute \(c,C>0\) such that
\[
             t_k\le C T Q(n,k,\chi)                                            \tag{1}
\]
for every such chain. On the homogeneous sticky directed cycle, with any advancement probability \(0<p\le1\), the reverse inequality \(t_k\ge cT Q(n,k,\chi)\) holds. There \(T=(n-1)/p,\ \pi_*=1/n\), so varying \(p\) realizes all \(\chi\) between zero and \(nk/(n-1)\) (by limits at zero). For any chain the possible \(\chi\)'s lie in this range, because \(1/\pi_*\le T+1\) and \(T\ge n-1\). Thus the bound has the optimal order at every feasible relative quota, with the cycle comparison about \(\chi\), not about separately matching \(T\) and \(\pi_*\).

In particular the worst ratio \(t_k/(T+k/\pi_*)\), over all \(n\)-state chains and all quotas, is of order \(\log n/\log\log n\). The counterexample gives the leading constant \(1/2\) for its own ratio at \(p=1/n,\ k=n\); we do not claim a sharp universal numerical constant. The convention counting \(X_1,\ldots,X_t\) instead changes worst-start expected times by at most one, so all these comparisons retain absolute constants.

## 1. Two ways to acquire visits to a given state

Fix a start \(o\). Let \(R_v=E_oT_v+E_vT_o\) for \(v\ne o\), where \(T_x\) counts the first hit including time zero. We have \(R_v\le2T\). The probability \(r_{ov}\) that an excursion from \(o\), through its first positive return to \(o\), hits \(v\) is \(1/(\pi_o R_v)\). Indeed the excursion's expected duration is \(1/\pi_o\) by Kac, and the number of iid excursions used through the first successful one is geometric of parameter \(r_{ov}\). Its use at index \(j\) depends only on the preceding excursions, so Wald gives \(R_v=1/(\pi_o r_{ov})\). Reversing the roles gives \(r_{vo}=1/(\pi_v R_v)\); no chain reversibility is used. Self-loop steps are legitimate excursions of length one.

Starting at \(v\), the number of observations of \(v\) up to but not including the first subsequent hit of \(o\) is geometric on \(1,2,\ldots\) with parameter \(r_{vo}\). This follows by marking the successive \(v\)-excursions that reach \(o\) before returning. Thus in an \(o\)-excursion the \(v\)-count is zero unless \(v\) is hit; conditional on hitting it, that count has this geometric law by the strong Markov property at the first \(v\)-hit.

*Cover-and-return rounds.* Start at \(o\), run until all vertices have been seen, then finish at the first return to \(o\) at or after that time. The mean is at most \(2T\). For \(v\ne o\), each round contains the segment from its first \(v\)-hit through the next hit of \(o\); so its \(v\)-count at least contains a geometric count of parameter \(r_{vo}\). Across \(m\) rounds these lower counts are iid by restarting at \(o\). Thus, with \(u=k/\pi_*\),
\[
 \Pr(\text{fewer than \(k\) visits to \(v\) in the \(m\) rounds})
 \le \Pr(\operatorname{Bin}(k-1,r_{vo})\ge m)
 \le \left(\frac{e u}{m R_v}\right)^m.                                        \tag{2}
\]
The binomial identity is the usual geometric waiting-time identity, including probability zero if \(k-1<m\).

*Ordinary root-return rounds.* For \(j\) excursions from \(o\), put \(a=j/\pi_o\); their mean total duration is \(a\). If \(G\) is geometric of parameter \(r_{vo}\), then
\[
 E e^{-r_{vo}G}
     =\frac{r_{vo}}{e^{r_{vo}}-1+r_{vo}}\le \frac12 .
\]
Apply the independent excursion mark description and exponential Markov inequality to the sum of the \(v\)-counts. It gives
\[
 \Pr(\text{fewer than \(k\) visits to \(v\) in the \(j\) excursions})
   \le \exp\left(\frac{u-a/2}{R_v}\right).                                     \tag{3}
\]
If \(a\ge4u\), this is at most \(\exp(-a/(4R_v))\), and \(j=\pi_o a\ge4k\) guarantees the root has enough observations. For all counts one may use each round as a half-open observation interval, avoiding any duplication at concatenation times.

## 2. Optimal allocation between the two kinds of rounds

Put \(g=\log(2+L/\chi)\) and \(q=1+\chi+L/g\). Use
\[
          m=\lceil Kq\rceil,\qquad
          j=\lceil4K\pi_o Tq\rceil,\qquad a=j/\pi_o
\]
for a sufficiently large numerical constant \(K\). A stage consists of the \(m\) cover-and-return rounds followed by the \(j\) ordinary root returns. Its mean duration is \(O(Tq)\), because \(1/\pi_o\le T+1\le2T\), and \(a\ge4u\). All clocks are part of the actual chain and the stage ends at \(o\).

If \(R_v\le Tq/L\), (3) bounds the failure for \(v\) by \(e^{-K L}\). If \(R_v>Tq/L\), then
\[
                 \frac{mR_v}{e u}
                  \ge \frac K e\, \frac{q^2}{\chi L}.
\]
Writing \(s=L/\chi\), the last fraction without \(K/e\) is at least \(\max(1/s,s/\log^2(2+s))\). There is an absolute \(K_0\) such that for every \(s>0\),
\[
 \log\left(\frac{K_0}e\max\{1/s,s/\log^2(2+s)\}\right)
                 \ge \tfrac14\log(2+s).
\]
Indeed the ratio inside, after dividing by \((2+s)^{1/4}\), has a strictly positive infimum by continuity, divergence at both zero and infinity, and positivity on compact intervals. Hence (2) bounds the far-state failure by \(e^{-K L/4}\). A union bound over the states, using no independence between their events, gives stage success probability at least \(1/2\) for numerical \(K\) large enough. Start a new stage at \(o\) after a failure, counting only new observations. The choice to use a stage is measurable before it begins, at \(o\), and its mean duration is unchanged by past outcomes. The expected physical time until the end of the first successful stage is at most twice its mean. This gives \(O(Tq)\) uniformly over the start \(o\). Finally \(k\) ordinary covers in successive observation windows cost at most \(k(T+1)\): begin each new window one step after the last so observations are not shared. The minimum proves (1).

In particular, for \(L\) large, \(q/(1+\chi)=O(L/\log L)\). For \(\chi\le\sqrt L\) use \(g\ge\tfrac12\log L\); for \(\chi>\sqrt L\) use \(g\ge\log2\) and \(1+\chi\ge\sqrt L\). Bounded \(n\) is absorbed into the constants.

## 3. Matching lower at every relative quota

Consider the cycle with advancement probability \(p\), so \(T=(n-1)/p\). We already have \(t_k\ge T\), and \(t_k\ge (k-1)n\) from Kac at any fixed target. If \(k=1\) we are done. Otherwise set \(\mu=(k-1)p\), so \(\mu\le\chi\le4\mu\), and \(\log(2+L/\mu)\) is comparable to \(\log(2+L/\chi)\). It suffices to obtain the extra lower bound of order
\[
                    T\min\{k-1,L/\log(2+L/\mu)\}
\]
when this minimum is large compared to \(1+\mu\).

We may assume \(p\le1/2,\ \mu\le L/16\), since if either fails the Kac and ordinary-cover lower bounds already control (1) (use the cap \(k\) if \(p>1/2\)). Write
\[
                       r=\left\lfloor \tfrac18
                         \min\{k-1,L/\log(2+L/\mu)\}\right\rfloor .
\]
If \(r\) is bounded, the ordinary cover lower bound suffices. For \(1\le r\le k-1\), \(B\sim\operatorname{Bin}(k-1,p)\) obeys
\[
  \Pr(B=r)
      \ge (\mu/r)^r e^{-2\mu}
      \ge e^{-L/4};
\]
the first inequality uses \(\binom{N}{r}\ge(N/r)^r\) and \(1-p\ge e^{-2p}\); the second uses \(r\log_+(r/\mu)\le L/8\) and \(2\mu\le L/8\). The exact lap representation of the counterexample gives \(M-1=\max_{i\le n} B_i\) for iid copies. Thus \(\Pr(M-1\ge r)\ge1-\exp(-n e^{-L/4})\). On that event the \(k\)-cover clock is at least \(W_r\), the physical duration of \(r\) complete laps. In the actual path \(E W_r=nr/p\), \(\operatorname{Var} W_r=nr(1-p)/p^2\), so \(\Pr(W_r<nr/(2p))\le4/(nr)\). No independence of \(W_r\) and \(M\) is claimed. Combining the events by a union bound gives \(E\tau_{\mathrm{cov}}^{(k)}\ge c nr/p\) for large \(n\); bounded \(n\) is covered by the same Kac/cover bounds up to universal constants. This proves sharpness of (1).