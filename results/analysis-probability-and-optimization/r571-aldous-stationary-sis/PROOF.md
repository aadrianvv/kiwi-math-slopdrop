# A counterexample to the general stationary SIS threshold, and a marked-local-limit remedy

Research draft, 15 December 2026. The path construction and full-sequence obstruction in §3 adapt the same fast-initial-block and \(v_2(n)\)-subsequence construction used for SIR final size and ordinary bond percolation in [*When epidemic onset is not sharp*, December 12, 2026, Propositions 1 and 6 and Theorem 7](https://doi.org/10.5281/zenodo.25133920). The results here concern the different stationary, positive-field SIS process and a sufficient marked-local-limit remedy. They are not a new general quantifier-obstruction mechanism.

## 1. Exact question and conclusions

Let \(G_n\) be a deterministic connected graph on \(n\) vertices with symmetric edge weights \(w_{xy}\ge0\) and positive vertex rates \(\mu_x\). Consider the two-state continuous-time particle system in which an active site \(x\) switches off at rate \(\mu_x\), and an inactive site \(x\) switches on at rate
\[
 \epsilon+\theta\sum_{y:\,y\text{ active}} w_{xy}.
\]
For \(\epsilon>0\) this is an irreducible finite-state chain. Let \(Y_n(\theta,\epsilon)\) be the fraction active in its stationary distribution. All claims below concern this stationary fraction, not evolution from a few initial particles and not the proportion ever active.

[Aldous's Conjecture 1 in Oberwolfach Report 57/2017, printed p.3435](https://ems.press/content/serial-article-files/46721?nt=1#page=9), also [his December 2017 talk, slides 13 and 15–17](https://www.stat.berkeley.edu/~aldous/Talks/SIS_talk_short.pdf#page=16) and [April 2018 slide 24](https://www.stat.berkeley.edu/~aldous/Talks/columbia2018.pdf#page=24), assumes fixed \(0<\theta_*<\theta^*\) with
\[
 Y_n(\theta_*,\epsilon_n)\xrightarrow{\mathbb P}0,\qquad
 Y_n(\theta^*,\epsilon_n)\gg_{\mathbb P}0
 \tag{1}
\]
for every \(\epsilon_n\downarrow0\) sufficiently slowly. The notation in the original talks means
\[
 Z_n\gg_{\mathbb P}0
 \quad\Longleftrightarrow\quad
 \lim_{a\downarrow0}\limsup_{n\to\infty}\mathbb P(Z_n\le a)=0.
 \tag{2}
\]
The question is whether (1), perhaps with additional weak assumptions, implies deterministic \(\theta_n\in[\theta_*,\theta^*]\) with the corresponding conclusions at \(\theta_n-\delta\) and \(\theta_n+\delta\) for every fixed positive margin \(\delta\) and every sufficiently slowly vanishing field. As usual, the lower comparison only needs margins for which the lower parameter is in the domain. Throughout, a conclusion for every sufficiently slowly vanishing field means that there exists a deterministic lower envelope \(b_n\downarrow0\) such that it holds whenever \(\epsilon_n\downarrow0\) and \(\epsilon_n\ge b_n\) eventually. Our counterexample also applies to the variant requiring \(\epsilon_n/b_n\to\infty\).

**Counterexample.** Condition (1) is not sufficient, even for deterministic connected paths, with recovery rates all equal to one and all edge weights in \(\{1,4\}\). The unweighted rooted local limit is the same line along the entire sequence. More strongly, for every \(\epsilon_n\downarrow0\) with
\[
 \epsilon_n\sqrt{\log(n+e)}\longrightarrow\infty ,
 \tag{3}
\]
(1) holds, but there is no deterministic sequence of thresholds satisfying the two conclusions for this field sequence. Thus even letting the proposed thresholds depend on that sequence does not repair the counterexample.

**Positive result with an additional hypothesis.** Suppose that degrees and edge weights are uniformly bounded, the recovery rates are uniformly bounded above and positive, and the finite networks rooted at uniform vertices converge in the marked local topology, with both edge weights and vertex recovery rates retained. Then the conjectured conclusion under (1) holds, with a single constant threshold. More generally, for all sufficiently slowly vanishing fields the stationary fractions converge at every fixed \(\theta>0\) to
\[
 h(\theta)=\mathbb E_{(G,o)}\left[
       \mathbb P_{G,\theta}^{\{o\}}(\xi_t\ne\varnothing\text{ for every }t\ge0)
                              \right],
 \tag{4}
\]
where \((G,o)\) is the marked local limit and \(\xi\) is the process with no external activations. The lower envelope in this all-\(\theta\) conclusion may depend on the graph sequence. The zero-field path process in (4) is on the limiting network, not on a finite network with zero field. The limit need not be ergodic as a rooted-network law.

The bare statement, without a further hypothesis, is the one refuted. The positive result gives one setting in which an additional hypothesis works; it is not a claim that local convergence is necessary. Notice that a steady-state law with exogenous activations differs from both the final size of an SIR process and the metastable law of a finite process conditioned on not becoming empty.

## 2. Graphical localization

We give the estimates on which both conclusions rest. The use of arrows and recovery marks is the standard construction of [Harris, 1978](https://doi.org/10.1214/aop/1176995523).

For each oriented edge \(x\to y\), put Poisson arrows of rate \(\theta w_{xy}\); each site has independent Poisson recovery marks of rate \(\mu_x\) and external activation marks of rate \(\epsilon\). Given a target \((x,0)\), let \(C_t(x)\) be the sites at time \(-t\) that can connect by directed arrow paths, avoiding recovery marks, to that target. The sets \(C_t(x)\) ignore external marks. Read backwards, the family is distributed as the ordinary process from \(\{x\}\) after reversing the arrow orientations. Since weights are symmetric, this is the same process with zero external activation. Bounded degree and bounded rates make this process nonexplosive; an elementary spatial bound is given below.

The indicator that the target is active when started with all sites inactive at time \(-T\) is the indicator of at least one external mark in its backward space-time cluster down to \(-T\). If the initial configuration at \(-T\) is changed, the two indicators can differ only when \(C_T(x)\ne\varnothing\) and there is no external mark in that space-time cluster. On \(C_T(x)\ne\varnothing\) the volume of that cluster is at least \(T\), because the backward path family has not yet become empty. Conditional on the arrows and recovery marks, the external marks form independent Poisson processes. Therefore, uniformly over initial configurations, a coupling to the stationary indicator differs with probability at most \(e^{-\epsilon T}\). In the finite case one may start a stationary sample at \(-T\) independently of the later clocks; the same bound applies. On an infinite limiting graph, the indicator defined by permitting external ancestors at all finite times in the past has this same approximation bound by monotone extension. Only this well-defined infinite-graph indicator is needed.

Also restrict the computation to the induced graph ball \(B(x,R)\). If this changes the time-\(T\) indicator then some backward path uses at least \(R+1\) arrows before backwards time \(T\). If maximum degree is \(D\), maximum edge weight is \(W\), and \(0\le\theta\le\Theta\), dropping all recovery restrictions and using ordered arrow times gives
\[
 \mathbb P(\text{such a path})
 \le q(T,R):=\min\left\{1,\frac{(D\Theta W T)^{R+1}}{(R+1)!}\right\}.
 \tag{5}
\]
Indeed there are at most \(D^{R+1}\) possible consecutive vertex sequences. For each, the expected number of chronologically ordered distinct arrow times is bounded by \((\Theta W)^{R+1}T^{R+1}/(R+1)!\) by the Poisson factorial moment formula, including if an oriented edge is repeated at different times. A path with more arrows has an initial segment with exactly this many. This proves the inequality by a union bound. In particular visits from any fixed root during a finite time interval stay in a finite random ball almost surely on the locally finite limits considered here.

For the finite networks, write \(Z_x(T,R)\) for the indicator computed from empty initial data in the time interval and ball just specified. Its expected absolute difference from the stationary indicator is at most
\[
 e^{-\epsilon T}+q(T,R).
 \tag{6}
\]
If two vertices have graph distance greater than \(2R\), their localized indicators use disjoint sets of clocks and are independent. The variance of \(n^{-1}\sum_x Z_x(T,R)\) is consequently at most \((1+D+\cdots+D^{2R})/n\). Compare to the global fraction by (6), both in expectation and in probability. It follows that
\[
 Y_n(\theta_n,\epsilon_n)-\mathbb E Y_n(\theta_n,\epsilon_n)
   \xrightarrow{\mathbb P}0
 \tag{7}
\]
whenever (3) holds and \(0\le\theta_n\le\Theta\). For this, take \(T_n=\sqrt{\log(n+e)}\) and \(R_n=\lceil(\log(n+e))^{3/4}\rceil\). Then the variance bound goes to zero since \(D\) is fixed, \(q(T_n,R_n)\to0\) by \(R_n/T_n\to\infty\), and (6) goes to zero by (3). This concentration statement itself needs no convergence of the graphs.

Conditional on the arrow and recovery marks over the entire past, the probability of some external ancestor is \(1-e^{-\epsilon A}\), where
\[
 A=\int_0^\infty |C_t(x)|\,dt.
\]
If the backward process dies out, \(A<\infty\) by finite-time nonexplosion. Otherwise \(A=\infty\). Thus on a fixed limiting network,
\[
 \mathbb E[1-e^{-\epsilon A}]
 \ \longrightarrow\
 \mathbb P_{G,\theta}^{\{x\}}(\xi_t\ne\varnothing\text{ for every }t\ge0)
 \quad(\epsilon\downarrow0)
 \tag{8}
\]
by bounded convergence. The same identity holds after averaging over a random rooted limiting graph. It makes precise the order of limits responsible for the appearance of survival in (4).

## 3. The path construction

For the ordinary rate-one-recovery contact process on the line, with rate \(\lambda\) per incident edge from an active neighbor, let \(H(\lambda)\) be the survival probability from one site. The classical [Harris contact-process theorem](https://doi.org/10.1214/aop/1176996493) gives \(0<\lambda_c<\infty\) with \(H(\lambda)=0\) below \(\lambda_c\) and \(H(\lambda)>0\) above \(\lambda_c\); no assertion at equality is needed. Set \(L=\lambda_c/4\) and \(U=\lambda_c\).

We use the initial fast block and \(v_2(n)\) arrangement of [the earlier SIR and bond-percolation counterexamples](https://evidencepress.org/releases/epidemic-onset-not-sharp/), here with SIS edge weights and a stationary external field. For positive integers \(n\), put \(k(n)=v_2(n)\) (the exponent of \(2\) in \(n\)), \(r_n=1/(2+k(n))\), and \(m_n=\lfloor n r_n\rfloor\). Give the path on \(1,\ldots,n\) edge weight \(4\) between two vertices in the initial segment \(1,\ldots,m_n\), and weight \(1\) otherwise. All vertex rates are \(1\). For every fixed \(k\ge0\) there are infinitely many \(n\) with \(k(n)=k\); along that subsequence \(r_n=r^{(k)}=1/(2+k)>0\), but \(r^{(k)}\downarrow0\) as \(k\to\infty\).

For a fixed \(\theta>0\) and every field sequence in (3), (6)–(8) show that
\[
 Y_n(\theta,\epsilon_n)-
    \bigl[r_n H(4\theta)+(1-r_n)H(\theta)\bigr]
      \ \xrightarrow{\mathbb P}\ 0.
 \tag{9}
\]
In detail, discard the \(O(R_n+1)\) vertices near either path endpoint or the weight interface. The others have homogeneous radius-\(R_n\) balls. On them the expectation of \(Z_x(T_n,R_n)\) is exactly the corresponding localized expectation on the infinite rate-\(4\theta\) or rate-\(\theta\) line. In both the finite and infinite setting the uniform bound (6) tends to zero; the two infinite expectations converge to the survival probabilities by (8). The proportions of the two types differ from \(r_n,1-r_n\) by \(O((R_n+1)/n)\), and random fluctuations vanish by (7). The same reasoning would also work with the endpoints joined into a cycle and the two constant-type arcs kept.

Take \(\theta_*=\lambda_c/8\) and \(\theta^*=2\lambda_c\). Both terms at the first rate are zero. At the second they are both at least \(H(2\lambda_c)>0\), by monotonicity in the rate. This is (1), uniformly in the sense of the same field condition (3).

Now fix any one field sequence satisfying (3) and suppose there is a deterministic threshold sequence satisfying both phase conclusions at every fixed positive margin. Fix a small \(\delta_0>0\) such that \(\delta_0<\theta_*/2\) and \(L+2\delta_0<U\). On any fixed-\(k\) subsequence, eventually
\[
 \theta_n\ \le\ L+\delta_0.
 \tag{10}
\]
Otherwise along infinitely many sizes in that subsequence we would have \(\theta_n-\delta_0/2>L+\delta_0/2\). At the fixed comparison rate \(L+\delta_0/2\), (9) gives a strictly positive limiting density \(r^{(k)}H(4L+2\delta_0)\), and monotone coupling in \(\theta\) contradicts the required subcritical limit at margin \(\delta_0/2\).

On the other hand, for each such fixed-\(k\) subsequence and eventually by (10), \(Y_n(\theta_n+\delta_0,\epsilon_n)\) is stochastically dominated by the fraction at the fixed rate \(L+2\delta_0\). By (9) the latter converges in probability along that subsequence to
\[
 r^{(k)}H(4L+8\delta_0)\ \le\ r^{(k)},
\]
as \(L+2\delta_0<U=\lambda_c\). For any \(a>0\) choose a fixed \(k\) with \(r^{(k)}<a/2\). Along its infinite subsequence the probability of \(Y_n(\theta_n+\delta_0,\epsilon_n)\le a\) tends to one. Hence the full-sequence \(\limsup\) of that probability is one for every \(a>0\), directly contradicting (2).

This does not rely on treating rarity over the integer sizes as a probability distribution: each \(k\) needed in the argument is fixed on its own infinite deterministic subsequence. Nor can an unspecified slow-field requirement save the statement. For any proposed lower envelope \(b_n\downarrow0\), the field \(\max\{\sqrt{b_n},(\log(n+e))^{-1/4}\}\), after discarding finitely many sizes if needed, decreases to zero, satisfies (3), and is eventually above \(b_n\). It even dominates \(b_n\) in ratio when \(b_n>0\).

## 4. A convergent marked local environment does give a threshold

Retain the boundedness assumptions in §1. Use marked local convergence in its usual explicit sense: for every fixed radius, the laws of the rooted balls of uniform vertices converge with the rooted graph topology and the edge and vertex marks. The additional hypothesis is on marked networks: knowing only unweighted local convergence is not sufficient, as §3 shows.

Let \(m_n(\theta,\epsilon)=\mathbb E Y_n(\theta,\epsilon)\). For fixed \(\theta,\epsilon>0\), use (6) with fixed \(T,R\) for the expectation. The mean of the localized indicator is a bounded continuous function of the marked rooted radius-\(R\) ball. Conditional on a fixed combinatorial ball, this follows by coupling the finitely many Poisson clocks using their rates: the chance that any clock differs by time \(T\) is bounded by \(T\) times the sum of the absolute rate differences. Thus local convergence gives convergence of the averages of these localized expectations. Send \(R\to\infty\) at fixed \(T\), and then \(T\to\infty\). From (6) and the full-past construction,
\[
 m_n(\theta,\epsilon)\ \longrightarrow\
 m_\infty(\theta,\epsilon)
 :=\mathbb E_{(G,o)}\mathbb E_{G,\theta}^{\{o\}}[1-e^{-\epsilon A}].
 \tag{11}
\]
The inner expectation denotes the zero-field dual process, with its space-time volume \(A\). By (8),
\(\inf_{\epsilon>0}m_\infty(\theta,\epsilon)=h(\theta)\). This holds for each fixed \(\theta\), and no interchange with a finite-network zero-field stationary limit is made.

Here is an explicit diagonalization to a *single* slow-field envelope. List all positive rational \(\theta\)'s, both bracket endpoints if given, and, if needed, every discontinuity point of the monotone function \(h\) (there are at most countably many). For each integer \(j\ge1\), take \(\epsilon^{(j)}=1/j\) and choose \(N_j\) strictly increasing, with \(N_j\ge j\), so that (11) differs by at most \(1/j\) at \(\epsilon^{(j)}\) on the first \(j\) listed test rates for all \(n\ge N_j\). Write \(j(n)=\max\{j:N_j\le n\}\) for sufficiently large \(n\). Put \(b_n=\max\{1/j(n),(\log(n+e))^{-1/4}\}\), extended monotonically over the finitely many earlier indices. For every \(\epsilon_n\downarrow0\) eventually at least \(b_n\), monotonicity in \(\epsilon\) yields
\[
 \begin{split}
 \liminf_n m_n(\theta,\epsilon_n)
     &\ge \liminf_n [m_\infty(\theta,1/j(n))-1/j(n)]=h(\theta),\\
 \limsup_n m_n(\theta,\epsilon_n)
     &\le \inf_j m_\infty(\theta,1/j)=h(\theta)
 \end{split}
 \tag{12}
\]
at each listed \(\theta\). The first inequality uses the diagonal choice for large \(n\), and the second compares to each fixed \(1/j\) eventually and uses (11). At every unlisted \(\theta\), \(h\) is continuous there, so rational monotone bounds in \(\theta\) give (12) too. Monotonicity for these purposes follows by coupling arrow and external marks by thinning and taking the full-past limits, which give the respective stationary laws on finite graphs. From (7) we obtain convergence in probability to (4) for every fixed \(\theta>0\) and every field sequence in this one slow class.

If (1) holds, choose a field slow enough for both it and (12). It follows that \(h(\theta_*)=0\) and \(h(\theta^*)>0\). Hence
\[
 \theta_c:=\inf\{\theta>0:h(\theta)>0\}\ \in\ [\theta_*,\theta^*].
\]
For every fixed positive margin, \(h(\theta_c-\delta)=0\) if the argument is positive and \(h(\theta_c+\delta)>0\), by monotonicity and the definition of the infimum. Equation (12) with (7) gives the desired phase conclusion for the same slow field envelope and the constant sequence \(\theta_n=\theta_c\). Nothing about behavior at the critical value itself is required. The mechanism is the uniform \(e^{-\epsilon T}\) memory bound for the stationary field process before the slow-field diagonal limit, not an interchange of arbitrary long time with local weak convergence.

## 5. Priority and scope

- In [Aldous's December 2017 talk, slide 17](https://www.stat.berkeley.edu/~aldous/Talks/SIS_talk_short.pdf#page=17), a local weak-limit route for the SIS conjecture is suggested but marked as a “wrong” soft approach without completing the explanation. The conclusion of §4 is only under the indicated bounded-local marks and sufficiently slow fields; it identifies the onset by global survival, not by local survival or by an extinction scale on the finite graph.
- Closest quantifier precedent: [*When epidemic onset is not sharp*, December 12, 2026, Propositions 1 and 6, and Theorem 7](https://evidencepress.org/releases/epidemic-onset-not-sharp/), indexed as [aiXiv:2612.04229](https://aixiv.online/abs/2612.04229), already uses this same initial block length \(\lfloor n/(2+v_2(n))\rfloor\) and full-sequence obstruction for Aldous's **different** SIR final-size question and the bond-percolation onset formulation. Its more substantial four-regular example preserves a nontrivial random mixture along all subsequences in a no-reinfection model. Those are not asserted as new here. Our stationary reinfection process with a vanishing external activation rate has a deterministic density asymptotic in (9) and failure caused by arbitrarily small positive recurrent densities, not by a nondegenerate random mixture or one-way connectors. The present positive statement uses marked local convergence and is consistent with a separate onset on each convergent subsequence.
- [Foxall 2014](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/convergence-and-monotonicity-for-a-model-of-spontaneous-infection-and-transmission/94BC4FB52AA8A9D55BD0B50886E796B0) treats the spontaneous finite process, incl. parameter monotonicity and exponential convergence; neither the model nor its finite-state monotonicity is novel here. [Jahnel–Lüchtrath–Mönch, arXiv:2505.22471](https://arxiv.org/abs/2505.22471) relate local limits to metastability and extinction in a process with no external activation. That is not the stationary small-positive-field regime or the all-sequence assertion treated here.
- The present note does not claim any results about measured contact networks or practical transmission parameters. A bounded source/title/primary-citation and public code search did not identify the exact stationary SIS counterexample or the paired bounded-degree marked-local statement. The classical graphical construction, one-dimensional survival input and analogous SIR quantifier failure are credited above.

## Reviewed companion from the December campaign

# K0443 — PASS upgrade R571. Harris ancestor field hit unique stationary; high truncated-degree/strong-component test ensures field hit, remaining weak groups finite row AND column sum, independent source clock files adaptive reveal yields random-root collision O(1/n). Diagonal mean limit with same floor gives subsequence theorem. Evidence Press Dec12 2026 Zenodo 25133920 SIR not SIS; old R571 already same two-weight paths and remedy. No duplicate rank.  **Scope:** Only uniform positive-field concentration over all symmetric finite rates, bounded recovery, and subsequence onset with common slow field floor; original counterexample and full-sequence local-limit remedy already R571.  Targeted latest literature search found no matching new residual result; no first-priority certification. See [aldous-sis-uniform-concentration-and-onset](supporting/aldous-sis-uniform-concentration-and-onset.md).
