# No simultaneous allele extinctions in the entire coming-down-from-infinity regime

Research manuscript, 18 December 2026. Independently checked within the project; not externally refereed. This addresses Labbé's Conjecture 1.8, independently of the first-positive-frequency question in the infinite-with-dust regime.

**Theorem.** Let $\Lambda$ be a nonzero finite measure on $[0,1]$ with $\Lambda(\{1\})=0$, and suppose the $\Lambda$-coalescent comes down from infinity. In the associated neutral $\Lambda$-Fleming–Viot process with diffuse initial law, almost surely all initial lookdown types have distinct extinction times. Hence there is an infinite sequence of Eves in the sense of Definition 1.4 of Labbé. No regular-variation assumption is required.

The exact primary question is Conjecture 1.8 on p. 7 of C. Labbé, [*From flows of $\Lambda$-Fleming–Viot processes to lookdown processes via flows of partitions*](https://arxiv.org/pdf/1107.3419v4#page=7), EJP 19 (2014), paper 55. His Theorem 1.6 gave the result when the branching exponent is regularly varying at infinity with index in $(1,2]$. The construction uses the rank separation argument in his Proposition 4.9 but strengthens its concluding conditioning step; fixed-time marginal convergence alone suffices. In particular we do not assert any uniform path result for the forward block count. A targeted search for later proofs of Conjecture 1.8 and non-simultaneous extinction outside regular variation found no exact match. Liu–Zhou's [2025 similarly named paper](https://arxiv.org/abs/2506.07067) concerns spatial support extrema, not these extinction times.

## 1. A small probability for two separated deterministic ranks

Use Labbé's order-preserving lookdown with standard càdlàg Poisson flow of partitions $\widehat\Pi$. All initial labels are distinct almost surely. Let $d(j)$ be the extinction time of type $j$ and $L_t(j)$ its lowest current level, with $L_t(j)=\infty$ after extinction. By Labbé's Lemma 3.2, at every $t>0$ the living original types are precisely the initial prefix $1,\ldots,\widehat N_t$, where $\widehat N_t=\#\widehat\Pi_{0,t}$; those types and only those have positive frequency. In particular $d(1)=\infty$, $0<d(j+1)\le d(j)<\infty$ for $j\ge2$, and $d(j)\downarrow0$. The fixed-time law of $\widehat N_t$ is the law of the backward coalescent count $N_t$: by stationary flow increments $\widehat\Pi_{0,t}$ has the same law as $\widehat\Pi_{-t,0}$, whose one-parameter process with decreasing left endpoint is a $\Lambda$-coalescent (Labbé, Proposition 2.11). No joint-law identity between counts at distinct forward times is used.

Write
$$
\psi(q)=\tfrac12\Lambda(\{0\})q^2+
 \int_{(0,1)}(e^{-q x}-1+qx)x^{-2}\Lambda(dx),
\qquad v^{-1}(y)=\int_y^\infty \frac{dq}{\psi(q)} .
$$
The integral is finite for $y>0$ by the coming-down criterion. It is strictly decreasing, continuous, and tends to zero at infinity. [Berestycki–Berestycki–Limic, Theorem 1 and (6)–(9)](https://arxiv.org/pdf/0807.4278#page=5), Ann. Probab. 38 (2010), prove $N_t/v(t)\to1$ a.s. as $t\downarrow0$ for every such $\Lambda$; their pure Kingman case is classical and stated separately. We need only convergence in probability at deterministic times. Their atom-at-zero convention is the factor $1/2$ used here.

Fix $b>0$, and for integer $m\ge2$ put $t_m=v^{-1}((1+b/2)m)$. If $j\ge(1+b)m$ and $d(m)=d(j)$, then either $d(m)\le t_m$ or $d(j)>t_m$. By the prefix property those events are respectively $\widehat N_{t_m}<m$ and $\widehat N_{t_m}\ge j$. Thus
$$
\sup_{j\ge(1+b)m}\mathbb P(d(m)=d(j))
 \le \mathbb P(N_{t_m}<m)+\mathbb P(N_{t_m}\ge(1+b)m)\ \longrightarrow 0 .
\tag{1}
$$
Both limits follow from the constant ratios to $v(t_m)$ on opposite sides of $1$. The same estimate tends to zero uniformly over $m\ge n$ as $n\to\infty$, by the ordinary sequence-tail supremum.

## 2. A possible tie can be seen from widely separated live ranks

Use the usual right-continuous augmentation of the partition filtration and of the measure filtration enlarged by the fixed label. Independently of the initial labels, the future flow from any finite stopping time for this filtration has its original law, by Labbé's Lemma 4.1. From a stopping time $\tau$ at which a particular old type is alive with lowest level $m$, its residual extinction time equals that of the rank-$m$ individual in the future flow from $\tau$, with every current level considered a new distinct ancestor for this purpose. Indeed the surviving new ancestors form an initial prefix at every future positive time by the same lemma on living types; an old type represented on a set of current levels survives exactly when that prefix intersects that set, equivalently when the prefix includes its least element $m$. This argument works simultaneously for two old types, regardless of their additional carriers.

If a tie can occur with positive probability, some adjacent pair $(j,j+1)$ ties with positive probability, by the order of extinction times and countability. Then $\eta:=\mathbb P(d(2)=d(3))>0$. To see the implication, start the ranks at $(2,3)$ and, if $j>2$, require the first $j-2$ effective reproduction events in the prefix $[j+2]$ to involve exactly its levels $1,2$. These events have strictly positive rate because $\Lambda$ is nonzero and has no atom at $1$ (also for pure Kingman); the overall rate of events involving at least two levels in the fixed prefix is finite. Each such event pushes both of the designated ranks up by one. The first hitting time of $(j,j+1)$ is an adapted stopping time; on its event of finiteness, apply the preceding reset. This is the initial step of Labbé's proof of Proposition 4.9.

Let $e=\xi_0(1)$, the level-$1$ type, and let $p_t=1-\rho_t(\{e\})$. It is a càdlàg functional of the partition history, by Proposition 2.13(ii); $p_0=1$, $p_t=0$ after $d(2)$. For $n\ge2$ define
$$
\sigma_n=\inf\{t\ge0:p_t<n^{-2}\}.
$$
It is finite and is a stopping time both in the full partition filtration and in that generated by the measure history and the fixed label $e$. The open-level first passage can be detected using rational times and right continuity. At $\sigma_n$ we have $0<p_{\sigma_n}\le n^{-2}$ a.s.: prior to it the mass is at least $n^{-2}$, and every negative jump of $p$ at a mass-$u$ reproduction replaces $p_{t-}$ by $(1-u)p_{t-}$ with $u<1$. Indeed Proposition 2.13(ii) identifies the left frequency with the left-limit partition, and at a mark of size $u$ the ordered unmarked slots have density $1-u$ and carry precisely the displaced old levels, apart from the parent; this is Labbé's Lemma 4.3. A finite Kingman update or no mark does not change frequencies. Right continuity at zero (also from weak convergence to the diffuse initial law) ensures $\sigma_n>0$.

For clarity, the sampling calculation at $\sigma_n$ is the one in Labbé's Proposition 4.9 proof, before (4.8). Conditional on the initial Eve label and the measure history at a deterministic time $t$, the levels $2,3,\ldots$ are i.i.d. samples from $\rho_t$. One can use the conditional de Finetti identity in [Donnelly–Kurtz, Theorem 4.1](https://www.stat.berkeley.edu/~aldous/206-Exch/Papers/donnelly1999a.pdf#page=26), then condition on level $1$ (which has label $e$ at every time). Alternatively, their Proposition 3.1 on exchangeability at measure-filtration stopping times gives the deterministic-time conditional identity here: for any event $H$ in the measure history up to $t$, apply exchangeability to the stopping time equal to $t$ on $H$ and to $T>t$ on $H^c$. For each bounded cylinder test minus its permuted version, the contribution at $T$ goes to zero by eventual fixation as $T\to\infty$, proving conditional exchangeability given the measure history at $t$. The empirical law is $\rho_t$, so de Finetti gives the conditional i.i.d. assertion before revealing level $1$. At $\sigma_n$, apply the identity first to dyadic times immediately above the stopping time, which are discretely valued stopping times in the enlarged measure filtration. Then pass down to $\sigma_n$. Each fixed level is constant on a sufficiently small right interval (only finitely many effective events on a finite prefix on compact intervals), while $p_t$ is right continuous. Thus the finite Bernoulli sampling identities hold at $\sigma_n$ conditional on $p_{\sigma_n}$.

Let $M_n=L_{\sigma_n}(2)$ and let $Z_n$ be the second level of type different from $e$. Then, conditional on $p_{\sigma_n}=p$, $(M_n,Z_n)$ has law $(1+G,1+G+G')$ for independent geometric variables of parameter $p$ supported on $1,2,\ldots$. Also $J_n=L_{\sigma_n}(3)\ge Z_n$, allowing $J_n=\infty$. Because $0<p\le n^{-2}$, $pG,pG'$ converge jointly to independent unit exponentials uniformly over this range (apply the geometric limit to any sequence of eligible $p$'s), and $pn\to0$ uniformly. Consequently for every $b>0$,
$$
\liminf_{n\to\infty}\mathbb P\big(M_n\ge n,\ J_n\ge(1+b)M_n\big)\ \ge\ \frac{1}{1+b}.
\tag{2}
$$
Here the ratio tail comes from $\mathbb P(E'>bE)=1/(1+b)$; the exponential variables avoid the equality boundary. This formulation avoids rounding in the exact geometric sum.

## 3. Conditioning on surviving ranks closes the contradiction

Choose $b>0$ so small that $\eta+1/(1+b)>1$. Let $B_n$ be the intersection of the event in (2) with $\{d(2)=d(3)\}$. The elementary probability lower bound for an intersection shows $\liminf_n\mathbb P(B_n)>0$. On this tie, since $p_{\sigma_n}>0$, type $2$ is still alive and hence type $3$ is still alive. Therefore $B_n$ can only occur with both $M_n,J_n$ finite. On that case, by the exact residual-extinction interpretation and the strong Markov property at $\sigma_n$,
$$
\mathbb P(B_n)=
 \mathbb E\left[
 \mathbf 1_{\{n\le M_n,\ (1+b)M_n\le J_n<\infty\}}
 \,p_{\rm tie}(M_n,J_n)
 \right],
\quad
p_{\rm tie}(m,j)=\mathbb P(d(m)=d(j))
$$
where the probability on the right uses a fresh flow. In particular the indicator in the expectation is past-measurable and the equality of residual lifetimes is a future event; an already extinct type is not assigned a fictitious rank. By (1) the expectation tends to zero, the desired contradiction. Thus no extinction times tie. By Labbé's Lemma 3.2 and Definition 1.4 the living-prefix ordering then gives the infinite Eve sequence. This does not address either the infinite-no-dust regime (Conjecture 1.10) or the second assertion of Conjecture 1.12.
