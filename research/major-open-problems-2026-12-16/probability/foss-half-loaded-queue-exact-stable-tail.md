# The exact infinite-variance waiting tail in a half-loaded two-server queue

Research proof, 18 December 2026.

**Theorem.** Consider a stationary FCFS \(M/G/2\) queue with arrival rate one, two unit-speed servers, and iid service requirements \(V\), independent of the arrivals, with \(EV=1\). Suppose \(\overline F(x)=P(V>x)\) is regularly varying of index \(-\alpha\) with \(1<\alpha<2\). Put \(a_b=1/\overline F(b)\). Let \(L_t\) be the mean-zero spectrally positive \(\alpha\)-stable Lévy process with Lévy measure \(\alpha x^{-1-\alpha}\,dx\) on \((0,\infty)\), and \(M=\sup_{0\le t\le1}L_t\). For the stationary waiting time \(W\) before service,
\[
 P(W>b)\ \sim\ a_b\,\overline F(a_b)\,
 \frac{E M^{\alpha(\alpha-1)}}{\alpha-1}.
 \tag{1}
\]
In particular the constant is finite, positive, and depends on the service law only through the tail scale already displayed. This is the exact equivalent in the infinite-variance regularly varying \(M/G/2\) subcase of [Foss's 2009 Erlang conference problem (i), p. 4](https://old.math.nsc.ru/LBRT/v1/foss/Open_Erlang_Revised.pdf#page=4), which asks for integer-load asymptotics at least for some regularly varying service laws. [Blanchet–Murthy, *Queueing Systems* 81 (2015), arXiv:1502.04431, Theorem 1](https://arxiv.org/pdf/1502.04431#page=4) gave a two-sided order bound in the infinite-variance pure-power case. Their regeneration bound and reset-before-delay error estimate are used here. The new step is extracting the exact integrated stable-path constant, including arbitrary slowly varying factors. No result is claimed here for \(\alpha\ge2\) or general renewal input. Searches for the exact equivalent and later half-loaded queue tails found no match.

## 1. Arrival-epoch regeneration and walk bounds

Use the sorted Kiefer–Wolfowitz workload \(Q_k=(U_k,V_k^{\max})\) immediately before arrival \(k\); to avoid confusion with service requirements write the fresh service and the following gap as \(B_k,T_{k+1}\). The updates add \(B_k\) to the smaller workload, subtract the next gap from both and take positive parts, then sort. Thus \(W\) has the stationary law of \(U_k\). Let \(Q_0=(0,0)\), \(\tau=\inf\{k\ge1:Q_k=(0,0)\}\), and
\[
 {\cal R}_b(w)=E_w\sum_{0\le k<\tau_0}{\bf1}_{\{U_k>b\}},
\]
where \(\tau_0\) is the first return from zero or entrance from a nonzero state, as appropriate. The mean time to zero from \((u,v)\) is at most \(C(1+v)\), as in Blanchet–Murthy's Lemma 1. In the Poisson case this also follows directly: writing \(m=Ee^{-B}<1\), the conditional one-slot drift of the workload sum is \(-1+me^{-u}+e^{-v}\) by integrating the exponential gap. For \(v\) above a fixed \(R\) the drift is uniformly negative, so stopping the drift bound gives expected entrance time into \(v\le R\) at most \(C(u+v)\). Inside that set the next state is zero with probability at least \(e^{-R}m\), and the expected workload sum after one step is uniformly bounded. The expected time until a successful return is therefore bounded by the sum of a geometrically decaying sequence of expected trial costs (each trial includes one step and, if necessary, another entrance into \(v\le R\)). In particular \(E_0\tau<\infty\), and the regeneration formula gives \(P(W>b)={\cal R}_b(0)/E_0\tau\).

For a restart at \(w=(u,v)\), index the fresh pairs by \(i=1,2,\ldots\), set \(S_0=0\), \(S_k=\sum_{i=1}^k(B_{i-1}-T_i)\), and let \(Y_k\) be the one-server Lindley queue with these increments started from \(u\). Always \(U_k\le Y_k\), by the update and induction. Also \(V_k^{\max}\le \max(v,\max_{j\le k}Y_j)\), because each updated previously smaller coordinate is at most its matching one-server workload. In particular both
\[
 Y_k\le u+2\max_{j\le k}|S_j|,\qquad
 V_k^{\max}\le v+2\max_{j\le k}|S_j|
 \tag{2}
\]
hold. Let \(N(v)\) count arrivals with cumulative gap at most \(v\), and set \(Z(v)=\max_{j\le N(v)+1}|S_j|\) for deterministic \(v\ge0\). Uniformly in \(v\ge0\) and \(x\ge1\),
\[
 P(Z(v)>x)\le C(v+1)\overline F(x).
 \tag{3}
\]
For a deterministic \(n\), the corresponding centered-service partial-sum maximum is bounded by \(Cn\overline F(x)\): truncate the increments \(B_i-1\) at \(x\) (changing the cutoff by a fixed factor if needed), charge their removed observations by a union bound, and use
\(E[|B_i-1|{\bf1}_{|B_i-1|>x}]\le Cx\overline F(x)\) and \(E[(B_i-1)^2{\bf1}_{|B_i-1|\le x}]\le Cx^2\overline F(x)\) from Karamata. If \(n\overline F(x)\) is small the removed mean accumulated across \(n\) is \(<x/2\), and Kolmogorov's maximal inequality gives the stated bound; otherwise increase the constant to make the bound trivial. The same bound holds for \(B_i-T_i\) at a deterministic \(n\), since the independent centered exponential-gap walk has a \(Cn/x^2\) maximal bound. At \(N(v)+1\), use independence of service sizes and the Poisson clock for the centered-service piece. For the centered-gap piece up to \(N(v)\), its maximum is bounded by \(\sup_{t\le v}|N(t)-t|\); for the next interval add \(1+E_v\) where \(E_v\) is the exponentially distributed forward gap at time \(v\). Doob's inequality and the exponential tail give (3) because \(x^{-2}=O(\overline F(x))\). Consequently, for any fixed \(c>0\) and all large \(b\),
\[
 P(Z(v)>cb)\le C_c(v+1)\overline F(b),\qquad
 E[Z(v);Z(v)>cb]\le C_c(v+1)b\overline F(b).
 \tag{4}
\]
The deterministic-time bound also gives \(E\max_{j\le n}|S_j|=O_M(b)\) uniformly for \(n\le Ma_b\), by integrating from \(b\) and using \(a_b\overline F(b)=1\).

## 2. Localization to the first large pulse

Fix thresholds \(d_-=\frac18,d=\frac14,d_+=\frac38\), and let \(\sigma=\inf\{k\ge0:V_k^{\max}>d_- b\}\). If \(\sigma<\tau\), write \((u,v)=Q_\sigma\). Then \(u\le d_-b\) because the unserved coordinate from immediately before \(\sigma\) can only decrease, and \(v\le d_-b+B_{\sigma-1}\). There is no reward before \(\sigma\). For each \(i<\sigma\wedge\tau\), the event that it is such an index and its workload state are determined before the fresh pair \((B_i,T_{i+1})\), and
\[
 E_0(\sigma\wedge\tau)\longrightarrow E_0\tau
 \tag{5}
\]
by domination and finiteness of the maximum of the workloads on each finite cycle. This permits bounds at the trigger by summing over all such potential arrival indices, with fresh mark law and mean number at most \(E_0\tau\).

Let \(\kappa=\inf\{k\ge0:U_k>db\}\) and \(\beta=\inf\{k\ge\sigma:V_k^{\max}\le d_+b\}\). The expectation of the entire cycle reward on \(\{\beta\le\kappa,\sigma<\tau\}\) is \(O(b^2\overline F(b)^2)\), exactly Blanchet–Murthy's \(B_2(b)\) estimate (Lemma 15, with these fixed thresholds). Its hypotheses (regularly varying service tail, independent interarrival tail \(o(\overline F)\), unit mean ratio and unbounded gap support) hold. In their proof the restart state has \(V_\beta^{\max}\le3b/8\), so apply their Lemma 16 with parameter \(7/16\) (strictly between \(3/8\) and \(1/2\)) to satisfy both the strict state bound and the lemma's cutoff restriction. This is \(o(a_b\overline F(a_b))\): the two regularly varying indices as functions of \(b\) are \(2-2\alpha\) and \(\alpha(1-\alpha)\), and \((\alpha-1)(\alpha-2)<0\).

On the remaining event \(\beta>\kappa\) carrying positive reward, necessarily \(v>d_+b\). Restart at \(\sigma\). Until the first crossing of \(U>db\), a slot that changes the identity of the larger server while the previous larger workload exceeds \(d_+b\) must have an interarrival gap at least \((d_+-d)b\), or the old larger immediately becomes a new smaller still exceeding \(db\). Thus until the earlier of this crossing and the first such long gap, the larger workload is the original \(v\) decreased only by elapsed time, and that earlier index is at most \(N(v)+1\). This statement is used only on \(\{\beta>\kappa\}\), so the larger workload remains \(>d_+b\) before the earlier index. If the crossing comes first, (2) forces \(Z(v)>(d-d_-)b/2\), and at crossing the larger workload is at most \(v+2Z(v)\). The \(C(1+\text{larger workload})\) expected return bound at that stopping time, and (4), bound the associated expected reward by
\[
 C\big((v+1)^2\overline F(b)+(v+1)b\overline F(b)\big).
 \tag{6}
\]
More explicitly, before taking the return bound one keeps only the prefix event that a crossing occurred before the reset and before any long gap; this is measurable there. Replacing it afterward by the larger \(Z(v)\) event is only an upper bound.

For a long gap coming first, up to that step there is no reward and the larger workload immediately after the gap is \(\le v+B_{i-1}\). Use the expected return bound at that step (discarding any further required future event). Summing over \(i\le N(v)+1\) is legitimate because \(\{\sum_{j<i}T_j\le v\}\) depends only on the previous gaps, not the new \(T_i,B_{i-1}\). Consequently long gaps add at most \(C(v+1)^2e^{-(d_+-d)b}\) to (6).

If \(v\le\eta a_b\), the trigger in this remaining event requires \(B_{\sigma-1}>(d_+-d_-)b\), and \(v+1\le \min(1+d_-b+B_{\sigma-1},1+\eta a_b)\). Applying (5) as an upper opportunity count and Karamata to (6), the first term contributes at most \(C\overline F(b)(\eta a_b)^2\overline F(\eta a_b)\) for fixed \(\eta>0\) and large \(b\). Indeed \(E\min(B,\eta a_b)^2=O((\eta a_b)^2\overline F(\eta a_b))\) and the extra squared \(b\) on \(B>(d_+-d_-)b\) obeys the same order bound. The linear term contributes \(O(b^2\overline F(b)^2)\) since \(E[B;B>c b]=O(b\overline F(b))\). The exponential term is negligible for fixed \(\eta\). Together with the reset error, this yields
\[
 \limsup_{b\to\infty}
 \frac{E_0[\text{cycle reward};\,v<\eta a_b,\ \sigma<\tau]}{a_b\overline F(a_b)}
 \le C\eta^{2-\alpha}.
 \tag{7}
\]
At the other end \(v>M_0 a_b\) requires \(B_{\sigma-1}>M_0a_b-d_-b\). The linear expected return bound and (5) give
\[
 \limsup_{b\to\infty}
 \frac{E_0[\text{cycle reward};\,v>M_0a_b,\ \sigma<\tau]}{a_b\overline F(a_b)}
 \le C M_0^{1-\alpha}.
 \tag{8}
\]
Constants in (7)–(8) can be fixed before sending \(\eta\downarrow0,M_0\uparrow\infty\).

## 3. One pulse has a stable occupation profile

For fixed \(0<\eta<M_0\) and finite \(K_0\), uniformly for \(u\le K_0,\ \eta\le v/a_b\le M_0\),
\[
 \frac{{\cal R}_b(u,v)}{a_b}
   =G(v/a_b)+o(1),\qquad
 G(t)=\int_0^t P\!\left(\sup_{0\le r\le s}L_r>1\right)\,ds .
 \tag{9}
\]
To see this, take any sequence \(v/a_b\to t\in[\eta,M_0]\) and fix \(0<\gamma<t\). Put \(n=\lfloor (t-\gamma)a_b\rfloor\). By the law of large numbers for the gaps, with probability \(1-o(1)\) the originally larger server's residual stays at least \(\gamma a_b/2\) until step \(n\). The active one-server workload plus the next job requirement is \(o_P(a_b)\) uniformly through this horizon: (2) and the deterministic maximum bound give the workload bound, and the maximum of \(O(a_b)\) new service sizes is \(o_P(a_b)\) by the union bound since \(a_b\overline F(c a_b)\to0\). On the joint good event induction gives exact equality of the smaller workload and \(Y\) through step \(n\), with no server swap or return to zero. Reward before \(n\) differs in expectation from the corresponding one-server count by at most \(nP(\text{bad})=o(a_b)\). The remaining reward after \(n\) is bounded by the return estimate. On good paths \(V_n^{\max}=v-\sum_{j\le n}T_j\), whose expected contribution is at most \(v-n+E|\sum_{j\le n}T_j-n|=(\gamma+o(1))a_b\). On bad paths (2) bounds the expected larger workload by \(vP(\text{bad})+2E\max_{j\le n}|S_j|=o(a_b)\). Applying the Markov bound at the deterministic \(n\) on cycles still alive proves the residual error \(O(\gamma a_b)+o(a_b)\).

For each fixed \(s>0\), the initial \(u\le K_0\) has \(o(b)\) effect on the Lindley workload. From zero, by reversing the iid increments for a fixed terminal index, \(Y_{\lfloor s a_b\rfloor}\) has the law of \(\max_{0\le j\le\lfloor s a_b\rfloor} S_j\). The usual iid stable functional limit applies to \(b^{-1}S_{\lfloor a_b r\rfloor}\): \(a_b P(B>b x)\to x^{-\alpha}\) for \(x>0\), the negative tail is exponential, and the increments are centered. The stable maximum functional has the claimed fixed-time limit by the Skorokhod \(J_1\) continuous mapping theorem (deterministic positive times are not jump times). For almost every \(s\) this maximum distribution has no atom at 1, since it scales as \(s^{1/\alpha}M\) and \(M\) has at most countably many atoms. Dominated convergence, writing the scaled expected pre-\(n\) count as an integral over the step function in \(s\), then gives \(G(t-\gamma)\). Letting \(\gamma\downarrow0\) proves (9) along every sequence; compactness and continuity of \(G\) give uniformity.

Now average over the first trigger in a regenerative cycle. For clarity first count only potential trigger indices \(i<\sigma\wedge\tau\) where the prearrival larger workload is at most \(K_0\). Their expected number \(m_{b,K_0}\) tends to \(m_{K_0}=E_0\sum_{i<\tau}{\bf1}_{\{V_i^{\max}\le K_0\}}\) by dominated convergence, and \(m_{K_0}\uparrow E_0\tau\). A fresh \(B_i/a_b\) in any fixed compact away from zero induces the first trigger for large \(b\), except when \(T_{i+1}>\sqrt{a_b}\); on the complement \(v/a_b=B_i/a_b+o(1)\) uniformly and \(u\le K_0\). Conversely a first trigger with \(v/a_b\in[\eta,M_0]\) has \(B_i/a_b=v/a_b+o(1)\) on that gap event. The exceptional gap contributes at most \(C(1+M_0a_b)e^{-\sqrt{a_b}}E_0\tau\) by the conditional return bound and predictable opportunity count. The measures \(P(B_i/a_b\in dt)/\overline F(a_b)\) converge vaguely to \(\alpha t^{-\alpha-1}\,dt\), which charges neither endpoint. Thus (9), conditioning on the workload before the fresh mark and sandwiching endpoints displaced by \(o(1)\), gives the compact-range reward divided by \(a_b\overline F(a_b)\) tending to
\[
 m_{K_0} \int_\eta^{M_0}G(t)\alpha t^{-\alpha-1}\,dt
\]
for these bounded-state triggers. The omitted prearrival states cost at most \(C_{\eta,M_0}(E_0\tau-m_{K_0})\) in normalized expectation: by \(v>d_-b\) and \(v/a_b\ge\eta\) their independent service must exceed \(\eta a_b-d_-b\), and the posttrigger return estimate is \(\le C(1+M_0a_b)\). Let \(K_0\to\infty\), then \(\eta\downarrow0\) and \(M_0\uparrow\infty\) using (7)–(8). Regeneration divides out the factor \(E_0\tau\). Tonelli gives the normalized limit
\[
 \int_0^\infty G(t)\alpha t^{-\alpha-1}\,dt
 =\int_0^\infty P(s^{1/\alpha}M>1)s^{-\alpha}\,ds
 =\frac{E M^{\alpha(\alpha-1)}}{\alpha-1}.
\]
It is positive by the positive jumps of \(L\), and finite also directly: the critical-walk tail bound used for deterministic \(n\) in §1 passes to \(P(\sup_{r\le s}L_r>1)\le Cs\) by the stable limit (or by truncation of the stable Lévy measure), making the integral finite at zero for \(\alpha<2\); finiteness at infinity follows from \(\alpha>1\). This proves (1).
