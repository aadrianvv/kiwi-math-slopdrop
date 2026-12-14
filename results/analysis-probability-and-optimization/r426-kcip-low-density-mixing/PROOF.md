# Sharp worst-start mixing of the low-density constrained Ising process on tori

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r426.md). This is not peer review or formal verification.

**Proposed proof of the orders conjectured in [Pillai and Smith, Remark 1.1](https://arxiv.org/pdf/1708.03838#page=3).** Write $N=L^d$ for the **volume** of the nearest-neighbor torus, $d\ge2$ fixed. Let $p=c/N$ for fixed $0<c<\infty$. In a discrete step choose a site uniformly; if it has an occupied neighbor, resample its state as Bernoulli($p$), and otherwise do nothing. Work on nonempty configurations, with product stationary law conditioned nonempty.

**Theorem.** For worst-start total variation at threshold $1/4$,
$$
 \tau_{\rm mix}\asymp N^3 F,\qquad
 F=\begin{cases}1& d\ge3,\\ \log N& d=2.\end{cases}                 \tag{1}
$$
For continuous time with each site ringing at rate one the answer is $N^2F$ up to constants. The continuous-time order also holds if the update rate at a site with $j\ge1$ occupied neighbors is $c_j$, where $c_1=1$ and $0<c_j\le j$ are fixed, including the per-edge version $c_j=j$. Constants may depend on $d,c$ and these fixed rates. We consider sufficiently large $L$.

This is about the **modified** sharp torus prediction, not the earlier general mixing heuristic of Aldous. [Pillai and Smith, Theorem 2](https://arxiv.org/pdf/1501.05263#page=3) gave the $d\ge3$ lower bound and an upper bound with one extra logarithm, disproving the earlier heuristic. Their [two-dimensional Theorem 1](https://arxiv.org/pdf/1708.03838#page=3) gives upper order $N^3\log^{14} N$. [Hartarsky, Martinelli and Toninelli, Corollary 3.2](https://www.normalesup.org/~hartarsky/files/research/publi/CBSEP.pdf#page=7) give in particular continuous-time upper order $N^2\log^3 N$ for $d=2$ via stronger norms. [Shapira, Theorem 1.2](https://assafshap.github.io/papers/FA1f_gap.pdf#page=2) gives the sharp two-dimensional relaxation lower bound and hence the corresponding mixing lower bound. It is the **upper** estimates in (1) that are the point here.

We use the familiar comparison with coalescing walks, but count how many independent prospective trajectories must have been interrupted, not how long a global coupling remains valid. For sparse planar configurations one also needs to cancel the cost of most branching attempts against the subsequent remerger of their two daughters.

## 1. Bookkeeping in walk time

Change to time $t=p\,t_{\rm physical}$ and put $r=p/(1-p)\asymp N^{-1}$, $m=2d$. Set $c_0=0$. At a vacant site with $j$ occupied neighbors there is a birth attempt at rate one per such neighbor, accepted with probability $c_j/j$; at an occupied site death has rate $c_j/r$. These are the correct rates in walk time. We write $A$ for the occupied set,
$$
 K=\alpha(A)\quad\text{(maximum size of an independent subset)},\qquad
 U=\#\{\text{occupied sites with an occupied neighbor}\}.
$$
In particular $K\le|A|\le(m+1)K$. From a nonempty start put $k=K(0)$. Count the following special attempts, including rejected attempts:

* $J$: the target has at least one **nonisolated** occupied neighbor;
* $G$: it has at least two occupied neighbors, all isolated.

An ordinary birth from one isolated neighbor gives a dimer and does not increase $K$: in an independent set using the new site it can be replaced by its parent. The same holds for a $G$ birth. No birth decreases $K$; deaths never increase it. Therefore $K\le B:=k+J$ throughout. Each increase or decrease is by one.

For $0\le t\le C_0 N$, with any fixed $C_0$, we use
$$
 \mathbb E B(t)^q\le C_q k^q,\quad
 \mathbb E U(t)\le C k(e^{-a t/r}+r),\quad
 \mathbb E J(t)\le C k r(1+t),                                    \tag{2}
$$
and
$$
 \mathbb E\sum_{\substack{J\text{ or }G\\ \text{attempts }s\le t}}
                         B(s)^q\le C_q k^{q+1}.                    \tag{3}
$$
Here and below $q$ may be any fixed positive integer. Indeed the rate of $J$ is at most $C U$, total birth rate at most $C B$, and deaths at rate at least $aU/r$ all decrease $U$ by at least one. A birth adds at most $m+1$ to $U$. Thus the generator applied to $B^q$ is bounded above by $C_q B^{q-1}U$, and applied to $B^{q-1}U$ by
$$
 C_q B^q-a B^{q-1}U/r .
$$
Integration gives $\mathbb E B(t)^q\le k^q+C_q r(k^q+\int_0^t\mathbb E B(s)^q ds)$ and then (2) by Gronwall and the drift for $U$. All moments exist by bounded total clock rates at fixed $N$.

At every $G$ attempt, with conditional probability at least $a_0>0$, a **distinct** decrease of $K$ follows within time $r$: accept the birth, and make the first local change a death of a leaf of the new isolated star. Indeed there are $j\ge2$ mutually nonadjacent leaves; the first death being a leaf has uniformly positive probability within that time, and one may forbid all subsequent birth attempts in a fixed collar for time $r$. The star's independence number drops from $j$ to $j-1$ (including $j=2$). Require no intervening trial touching the star before the decrease. Such credits cannot overlap at the same death, since the component is unchanged in the meantime. Summing conditional expectations and using monotonicity of $B$ proves (3): total decreases by $t+r$ are at most $B(t+r)$, and the $J$ terms are bounded directly. The same estimates, with a change of constants, may use any bounded extension of the time range.

## 2. Independent prospective wires

Until a special attempt, an isolated monomer makes an adjacent dimer at rate one for each direction. Each endpoint of the dimer dies at rate $1/r$. In a free copy of these dynamics kill the copy at rate $b_*=2(m-1)$ while in the dimer state, representing another attempt from the dimer. We call this copy a wire. We can give each of any set of initially isolated monomers its own independent free wire, to be followed exactly until it is **touched**, meaning that one of its sites neighbors the target of a special attempt. The initiating wire, if still untouched, is included. An isolated monomer is treated as still the same wire through ordinary dimer moves. To construct the coupling, use the independent rate-one directed proposals and death clocks of the separate copies, running unrelated components by their own clocks. At the first shared target proposal involve all adjacent components, retire their untouched copies and use the true acceptance coin. A dimer's killing trial likewise retires the copy. Proposals not touching the wire cannot affect its clocks. After retirement the underlying independent prospective path may be completed without affecting the actual process. This construction works also in the presence of other occupied components.

Consider $s_0\le s\le N$, for a sufficiently large fixed $s_0$, and put $V_s=\min(s^{d/2},N)$. For a wire started at monomer $x$, transition masses to monomers have the upper bound
$$
 C\big((1+t)^{-d/2}+1/N\big),\qquad 0\le t\le N.                 \tag{4}
$$
They have lower bound $c_R/V_s$ for $s/3\le t\le s$ at all sites within distance $R\sqrt s$ of $x$, with fixed $R$ (enlarging $s_0$ if necessary). Also, from any monomer survival to time $s$ with a monomer endpoint has probability bounded below by a constant. The upper bound (4) holds for the position of either site of a dimer, also for the wire **without** killing and from an initial dimer. For the latter motion the probability of being a dimer is at most $Cr+\exp(-2t/r)$, at most $Cr$ starting at a monomer.

Here are details. Without killing the wire alternates independent exponential holding times of rates $m,2/r$. At completed cycles the displacements are i.i.d. simple nearest-neighbor steps made with probability $1/2$, otherwise zero, independent of the durations. At time $t\ge1$ the number of cycles is between $a t$ and $C t$ except with probability $C e^{-a't}$ by the exponential tails of the sums or Poisson domination. The dimer probability follows from the two-state chain. For a monomer start the expected dimer occupation time up to $s$ is bounded by $Crs\le C$; the killing weight is the exponential of minus $b_*$ times this time. Restrict for the lower bound to a sufficiently large fixed bound for this occupation time, a monomer endpoint and the indicated count range, an event of probability bounded below. For the lazy walk at $j$ cycles, the torus maximum bound $C((1+j)^{-d/2}+N^{-1})$ follows by Fourier summation of $\exp(-c j|a|^2/L^2)$ over frequency representatives, divided by $N$. The local central limit theorem on the lattice gives a lower bound of order $j^{-d/2}$ per lift at any bounded multiple of $\sqrt j$; when $j\gtrsim L^2$, include order $1+j^{d/2}/N$ such lifts by enlarging the multiple. These prove the estimates, with initial dimer handled by its first resolution.

For two prospective paths starting within $R\sqrt s$ define $W_{ij}$ as the time in $[s/3,2s/3]$ they are monomers at the same site, setting it to zero unless **both** survive to $s$ with monomer endpoints. Write $a_s=s/V_s$. The heat bounds imply
$$
 \mathbb E W_{ij}\ge c_R a_s,\qquad
 \mathbb E W_{ij}^2\le C a_s F,\qquad
 \mathbb E W_{ij}W_{i\ell}\le C a_s^2\quad(j\ne\ell).             \tag{5}
$$
For the first bound sum the product of lower bounds over order $V_s$ common possible sites and use terminal survival. For the second, after a coincidence at time $t$ the chance of another at $t+u$ is at most $C((1+u)^{-d/2}+1/N)$, of integral $O(F)$; drop terminal restrictions for the upper bound. For the last condition on the entire $i$-path and use independence and (4) for $j,\ell$.

Partition some of the starting monomers in groups of size $M\ge2$, within distance $R\sqrt s$ in each group. Include just within-group pairs. Every positive $W_{ij}$ forces at least one of the two wires to have been touched before $2s/3$, since otherwise their sites would be distinct throughout. In fact it forces a touch of a wire whose prospective path survives the whole block. If $H$ is the number of such surviving touched wires and $D_i=\sum_j W_{ij}$, pathwise $\sum_{i<j}W_{ij}\le\sum_{\text{such }i}D_i$. Cauchy–Schwarz and (5) give, for $n_0$ grouped monomers,
$$
 \mathbb E H\ \ge\ \frac{(\mathbb E\sum_{i<j}W_{ij})^2}{\sum_i\mathbb E D_i^2}
 \ \ge\ c_R n_0\,\frac{M a_s}{F+M a_s}.                           \tag{6}
$$
The survival restriction is important in the planar sparse range.

## 3. Contraction while $k$ is large

Run for time 1 first, then for time $s$. At time 1, $\mathbb E U(1)\le C r k$. If $\mathbb E K(1)\le 3k/4$, this already supplies a drop apart from subsequent $J$ costs. Otherwise with probability bounded below there are at least $k/3$ isolated monomers for large $N$, using (2), Cauchy–Schwarz, and the bound that at least $K-U$ occupied sites are isolated.

For $k\ge A F$ take
$$
                          s=C_* N F/k,                            \tag{7}
$$
where $C_*$ is sufficiently large and then $A>C_*$ sufficiently large, so $s_0\le s\le N$. In the latter case of the preceding paragraph, partition the torus into at most $C_d N/V_s$ boxes of diameter $R_d\sqrt s$, using one box when $s\ge L^2$. Form groups within boxes with
$$
 M=\lfloor \epsilon_d k V_s/N\rfloor
$$
for a sufficiently small constant $\epsilon_d$. Since $V_s\ge s$, choose $C_*$ large enough for $M\ge2$ and discard at most $k/6$ ungrouped monomers by rounding. We may use all isolated monomers. Then (6) is $\Omega(k)$ since $M a_s\gtrsim F$. Each special attempt touches at most a fixed number of wires. Thus there are in expectation $\Omega(k)$ such attempts by $1+2s/3$ on this alternative, averaged also over the event with enough monomers. Each $G$ has the positive expected decrease credit of §1; the charge for $J$ instead, including any growth, is at most $C\mathbb E J(1+s)=O(C_* F)$ by (2). The credits fit before $1+s$. Hence in both alternatives, taking $A$ sufficiently large after fixing all other constants,
$$
              \mathbb E K(1+s)\le (1-\epsilon)k\qquad(k\ge A F). \tag{8}
$$
In the first alternative one just adds the $J$ cost to $\mathbb E K(1)$. This proves all the large-state drift needed in $d\ge3$.

## 4. Cancellation of planar births

Here $d=2$, $k\le A F$ and the horizon is $T=1+N$. Put $h=N^{1/10}$, $D=N^{1/5}$. We prove the following accounting rule:

* Apart from an expected $C k/F$ exceptions, each $J$ can be charged against a distinct later decrease of $K$ by $T$.
* Such credits use only the descendants of a single isolated dimer at the trial, up to their remerger. In particular, they need not use any decreases credited to $G$ attempts which touch an initially untouched wire of §2 (initialized at time 1), provided we count the $J$ credits **after** time 1 for this joint use.
* The expected number of $J$ trials not arising from a lone, well-separated dimer, in the precise test below, is $o(1/F)$ even before checking for remerger.

### 4.1. Atypical surroundings

The rate of $J$ in a state is at most $C U$. Call a configuration clean if all its components are monomers and dimers. The expected number of $J$ attempts in unclean states is $O(r k^2)$, as follows. Let $V$ count the occupied sites in components of size at least three. Death in such a component decreases $V$ by at least one, at total rate at least $a V/r$. Birth can increase $V$ only at $J$ or $G$, and by at most $1+2m$ (only previously small components can be added to the count besides the newborn). Thus the drift of $BV$ is bounded above by $-a BV/r$ plus $C B$ times the instantaneous rate of special attempts, since $V\le C B$. By (3),
$$
                         \mathbb E\int_0^T B V\,dt\le C r k^2 .
$$
Use $U\le C B$ in unclean states.

In clean states we call a $J$ trial poorly separated if a neighboring dimer of the target has another component within distance $D$ of that dimer. The expected number of these is at most
$$
                      C k^3 r(1+D^2\log N).                       \tag{9}
$$
Indeed split clean time into stretches ending at the first special attempt, starting a new stretch upon return to cleanliness or immediately after a special attempt if still clean. From each start the dynamics until that attempt coincide with independent nonkilled monomer–dimer motions stopped at special attempts (add the special clocks). More explicitly ordinary proposals agree, and at any shared proposal or extra dimer attempt we stop the comparison before its effect. Consequently for bounding occupation integrals from above we may drop the stopping of these independent motions. For an ordered pair of motions the probability the first is a dimer and the second within $D$ at time $t$ is at most
$$
 C(Cr+e^{-2t/r})\min\{1,C D^2((1+t)^{-1}+1/N)\}
$$
by independence and (4). Integrating up to $T$ gives $C r(1+D^2\log N)$ (the estimates plainly hold up to $1+N$). Sum over pairs at each start by the strong Markov property. The sum of squared starting counts has expectation $O(k^3)$ by (3), since each new start after the first is charged to a distinct last special attempt and $B$ is unchanged between such attempts. This proves (9). Finally $J$ in the last $h$ units costs $O(k r h)$ by (2) and the instantaneous rate bound. These three errors together are $o(1/F)$ uniformly for $k\le A F$.

### 4.2. Isolated three-site experiment

Every remaining $J$ extends a single dimer to a three-site path, increasing $K$ by one while the component remains isolated. Conditional on its past and on this trial, with probability at least $1-C/F$ the resulting descendants remerge into one wire within time $h$, without outside contact or another intrinsic dimer trial. The first return from two to one independent sites gives a decrease of $K$.

To prove this, external influence across the initial distance $D$ during $h$ is negligible. Even retaining every newly occupied site, reaching or leaving the middle of this buffer requires a path of at least $D/3-O(1)$ time-ordered rate-one directed birth arrows. A union bound over starting sites and directions, with probability factor $h^j/j!$ for each length-$j$ path, is smaller than any inverse power of $N$. One can use independent rate-one arrows and uniform acceptance marks by the model definition. This estimate includes mere attempted contacts by allowing the final arrow. Death needs adjacency and does not enlarge the occupied set.

In the isolated experiment resolve adjacent components immediately at first, following the relative death probabilities. The initial triple resolves to a dimer (one wire) or to the two nonadjacent endpoints. For two monomers run rate-one proposals in all directions. On a proposal not touching the other, resolve the new dimer by a fair choice of endpoint. At a common neighbor, with probability
$$
                      (c_2/2)\,\frac{2}{2+c_2}>0
$$
an accepted triple loses an endpoint first, producing one wire. Otherwise the same two monomers remain. Thus the relative displacement follows a lazy simple planar walk until distance two, and at every visit to distance two has probability bounded below of merging on the next proposal. If it fails it is still at distance two or three.

The probability of not merging by $n$ proposals is $O(1/\log n)$ for $n$ of order $h$. Here are details. From any fixed site at distance three the probability of not reaching distance two within $j$ steps is $O(1/\log(2+j))$. For a lazy planar walk from 0 the last-visit decomposition up to $j$ bounds its probability of no positive return through $j$ by $(\sum_{l=0}^j P^l(0,0))^{-1}=O(1/\log(2+j))$ by the local central limit theorem. Prepend a prescribed path from 0 avoiding a positive return to get the corresponding bound for not hitting 0 from the fixed sites; this suffices. The torus has no effect up to order $h$ steps. The number of distance-two visits before merger has a geometric upper tail. Except with exponentially small probability in $\sqrt n$, there are fewer than $\sqrt n/3$ visits, so if $n$ steps are needed some excursion lasts at least $\sqrt n$ steps. Sum the last bound at each excursion start against the geometric tail of reaching it.

Restoring actual holding times changes the failure bound by $o(1/F)$. Try a sufficiently small fixed multiple of $h$ proposals: the exponential waits in the two-monomer state fit in $h/2$ with exponentially high probability. Each fast resolution costs mean $O(r)$ in time and has probability $O(r)$ of another birth attempt interfering, since the total local proposal rate is bounded. Sum these errors and use Markov's inequality for the total additional time. Any remerger considered here occurs at a death lowering $K$ from two to one locally. An immediate triple-to-dimer death is included.

The successful charges cannot use the same death: the local experiment has no other $J$ involving its descendants and no outside contacts up to its credit. Also if the $J$ occurs after time 1, all wires involved have then lost any untouched flag, so no trial during its successful experiment can be a $G$ touching a still untouched wire. Summing the failure probability over eligible $J$ by (2), along with §4.1, proves the rule. In using it, a credit is just a subtraction paired with one $J$ in the upper bound for $K$; no independence of different cancellation experiments is needed.

## 5. Sparse planar drift

Run from time 1 the prospective-wire comparison on $s=N$. If $\mathbb E K(1)>3k/4$, then with probability bounded below there are at least $k/3$ isolated monomers as in §3. For $k$ above a sufficiently large fixed constant, group at least $k/3-O(1)$ of them together in one group, and ignore the rest. Since $V_s=N$ and $k\le A F$, (6) gives
$$
                       \mathbb E H\ge a_A k^2/F .
$$
A touched wire surviving to the end in its prospective copy cannot have been retired by its own lone-dimer killing trial. All other $J$ touches of it require an unclean configuration or poor separation in §4.1: a dimer trial with no other component nearby touches just that dimer. Thus up to $o(1/F)$ in expectation and a fixed multiplicity, these touches require $G$ attempts involving at least one still untouched wire. Count **all** such $G$ attempts through $1+2N/3$, using the flag just before the attempt, not the future survival test. Their expected number is at least $a'_A k^2/F-o(1/F)$. The conditional credit of §1 applies to this count since the flag is known at the attempt without exposing future prospective paths. These decreases are in addition to the cancellations for $J$ after time 1 in §4.

For the initial unit of time the increase costs at most $Ckr$ by (2). Combining, or just using the drop at time 1 if $\mathbb E K(1)\le 3k/4$, gives for a sufficiently large fixed $K_0$
$$
 \mathbb E K(1+N)\le k-\epsilon k^2/F,\qquad
                     K_0<k\le A F,\quad d=2.                      \tag{10}
$$
Indeed $C k/F$ from uncanceled trials is absorbed by increasing $K_0$, and in the first-unit drop alternative use $k\le A F$. For bounded $k\le K_0$ the rule from the start of the block gives
$$
              \mathbb P(K(1+N)>k)\le C_{K_0}/F\qquad (d=2).       \tag{11}
$$

## 6. Bounded population and a common minorization

First, for all $d\ge2$ the expected time to reach $K\le K_0$ is at most $C N F$, increasing $K_0$ to include $A$ in $d\ge3$. Indeed inspect the process successively at the ends of the state-dependent blocks in (8) and (10). For $f(k)=1/(k+1)$ convexity gives an expected increase at least $(k-\mathbb E K_{\rm end})/(k+1)^2$. This is at least a fixed multiple of the block length divided by $N F$ in either range. Stop on reaching the bound, sum first over a bounded number of blocks and then take the limit, using $f\le1$. This proves the assertion uniformly over initial states.

We need a downward probability for small populations, uniform over all starting positions:
$$
          \mathbb P(K(1+N)<k)\ge a_{K_0}/F,\qquad 2\le k\le K_0.    \tag{12}
$$
From any state with $K\le K_0$ there is probability bounded below of no $J$ over any time of length at most $1+N$. Indeed suppress all $J$ clocks. Now $K$ cannot increase and the drift estimate for $U$ gives $\mathbb E\int U\,dt\le C_{K_0}$ on this interval. Weight the suppressed process by the exponential of minus the integrated $J$ rate to require no such attempt; by Jensen the cost is bounded. Equivalently this is the path density formula for competing exponential clocks.

Over the first unit of time $J$ occurs or $U(1)>0$ with probability $O_{K_0}(r)$. If a drop has occurred by time 1 with no $J$, use the preceding uniform no-$J$ probability for the remainder. Otherwise we need only treat $k$ monomers. Prescribe independent free trajectories of all $k$ for the next $N$ units. With probability at least $a/F$ all survive with monomer endpoints and a fixed pair coincide as monomers during $[N/3,2N/3]$, by (5), Cauchy–Schwarz and the survival bound for the others. Consequently there must be a first shared attempt by $2N/3$ on this event; no autonomous dimer kill precedes it. The probability that a first shared attempt involving a dimer occurs in this time is $o(1/F)$. Indeed, up to the first special attempt compare to independent motions, and integrate the rate for a dimer with a second motion at bounded distance: from monomer starts the pair bound is
$$
               C r\big((1+t)^{-d/2}+1/N\big),
$$
by (4), of integral $O(rF)$, with only boundedly many pairs. Hence with probability at least $a'/F$ the actual first special attempt is a $G$ in time, without any required condition on its future. With uniformly positive conditional probability it produces the credited drop before any $J$, and we may then require no $J$ to block end. For the drop, forbid any competing attempts for time $r$ or up to the desired first death; at bounded population the total proposal rate is bounded. This proves (12), using the Markov property at the attempt and the death. In particular the prospective survival event is used only to bound a probability up to the first attempt, not to condition the later dynamics.

For $d\ge3$ use a bounded number of blocks of length $1+N$ to reach $K=1$ and stay there at the block endpoints with uniformly positive probability, by (12) and the no-$J$ estimate. For $d=2$, from $k\le K_0$ over $\lceil F\rceil$ such blocks there is probability bounded below of no upward endpoint step and at least one downward step if $k\ge2$, or just no upward step if $k=1$. To see this, normalize the transitions on nonincrease at each step: the product of retained probabilities is bounded below by $(1-C_{K_0}/F)^{\lceil F\rceil}$ by (11), and under normalized transitions the chance of no drop from $k\ge2$ is at most $(1-a_{K_0}/F)^{\lceil F\rceil}$. Repeat a fixed $K_0$ times. The same argument holds for any number of blocks between $K_0\lceil F\rceil$ and a fixed larger multiple of $\lceil F\rceil$, using (11) for additional steps at one. In $d\ge3$ the analogous assertion uses (12) directly. Any remainder of less than one block can be covered at $K=1$ by the no-$J$ estimate.

By Markov's inequality the initial hitting stage succeeds by $C_1 N F$ with probability at least $1/2$. The preceding uniform bounds and strong Markov property now give, at a **common deterministic time** $C_2 N F$ with $C_2$ sufficiently large, a probability bounded below of $K=1$ from every start. Indeed the random remaining time after the first successful inspection contains enough blocks and is bounded by a constant times $N F$.

A configuration with $K=1$ is a single monomer or one dimer since the large torus is triangle-free. After one more unit of time it is a monomer with probability bounded below by (2). Run the free killed motion for an additional $N$ units. By (4) and its lower bound this gives at least $a/N$ probability of each specified singleton with no intervening intrinsic trial. Thus the transition kernel at a common time $O(N F)$ in walk units dominates a fixed positive multiple of the uniform law on singletons. Iterating the resulting total-variation contraction proves the claimed continuous-time upper bound after division by $p$.

## 7. Discrete clock and lower bound

For clarity we give the transfer without assuming uniform holding probability. The discrete transition $P$ is self-adjoint and positive semidefinite on $L^2(\pi)$ for the conditioned product law: each single-site rule is an orthogonal projection, resampling in permitted fibers and otherwise the identity. The Poissonization $Q_t=\exp(t(P-I))$ is the continuous site-rate-one process run for physical time $t/N$. Thus $Q_{T_*}$ has worst-start distance at most $1/64$ for $T_*=C N^3 F$ by §6. In particular its nonconstant eigenvalues are bounded above by $1/32$ by testing an eigenfunction at maximum absolute value. Positivity of $P$ implies
$$
 \|P^{\lceil T_*\rceil}g\|_2\le (1/32)\|g\|_2
$$
for centered $g$.

We use $\|\sup_{j\ge0}|P^j f|\|_2\le4\|f\|_2$. Indeed for a stationary chain, $P^l f(X_l)$ is the reverse martingale $\mathbb E[f(X_0)\mid X_l,X_{l+1},\ldots]$ by reversibility. Project onto $X_0$ and apply the $L^2$ maximal inequality to obtain the bound with constant 2 for even powers, then apply it to $P f$ for odd powers. For any set $A$ apply the inequality to $f=P^{\lceil T_*\rceil}(\mathbf1_A-\pi(A))$. Outside a set of stationary probability at most $1/4$, all later probabilities of $A$ differ from $\pi(A)$ by at most $1/8$, since $4\|f\|_2\le1/16$.

This good set of mass at least $3/4$ is hit by the discrete chain in $O(T_*)$ steps with probability at least $15/16$, uniformly in the start. Indeed at the ends of four successive Poisson-clock intervals of length $T_*$ the probability of missing it at all four observations is at most $(1/4+1/64)^4$, and the total step count exceeds $8T_*$ with probability $o(1)$. Apply the discrete strong Markov property at the first hit and allow at least $\lceil T_*\rceil$ additional steps at the deterministic target time. This bounds the discrepancy by $1/8+1/16$ for every $A$, proving (1)'s upper bound.

The lower orders are known as noted above; here is also a short test in this normalization. In physical continuous time let $D_A$ be the occupied-set graph-metric diameter. In $d\ge3$ take $g(A)=\mathbf1_{\{D_A\ge2\}}$; in $d=2$ take
$$
                   g(A)=\frac{\log\max(1,D_A)}{\log L}.
$$
Both have variance bounded below by considering one particle or two particles far apart. By reversibility the Dirichlet form is obtained by summing just the birth transitions. A birth adjacent to $x\in A$ increases the diameter by at most one and cannot affect $g$ for $|A|=1$. In $d\ge3$ a change requires an occupied pair at distance one, so the energy is $O(p N p^2)=O(N^{-2})$. In $d=2$ bound the squared increment for each possible parent $x$ by
$$
 \frac{C}{(\log L)^2}
          \sum_{y\in A\setminus\{x\}}(1+\operatorname{dist}(x,y))^{-2}.
$$
The energy is at most $C p N p^2\log L/(\log L)^2=O(N^{-2}/\log N)$ by the product law, since conditioning on nonempty costs a bounded factor. These bounds also allow the indicated fixed rates $c_j$. Testing a slow eigenfunction from a maximizing state gives the continuous-time lower bound, and division of the generator by $N$ for the discrete kernel gives its lower bound as well.
