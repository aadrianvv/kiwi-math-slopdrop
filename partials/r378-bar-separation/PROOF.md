# A tight BAR reflection system need not imply stability or state-space collapse

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

[Braverman, Dai and Miyazawa, *The BAR Approach for Multiclass Queueing Networks with SBP Service Policies*](https://arxiv.org/pdf/2302.05791) (2023 preprint; [2025 article](https://doi.org/10.1287/stsy.2023.0011)), abstract and §5 after Corollary 5.1, ask how the stability, state-space-collapse and matrix assumptions are related in general. We separate two implications. This is not a counterexample to their theorem, which **assumes** all three. Nor is it a classification of all implications. A separate [algebraic note](M-MATRICES.md) treats nonsingular M-matrices and distinguishes the printed tightness system from conditions on actual probabilities.

**Result.** Even for two stations, six classes, independent exponential primitives and deterministic acyclic routing, the source's Assumption 5.5 does not imply Assumption 5.3. Even **with** Assumption 5.3, it does not imply Assumption 5.4: the high counts can fail to vanish after multiplication by $r$. In fact the three outcomes (unstable; stable but no collapse; stable with high-priority uniform integrability) occur for identical matrices $A,R$ and vector $b$. In the first two examples even the limiting traffic vector, covariance matrix and physical load function coincide.

The mechanism is the classical Rybko–Stolyar virtual station (see [Bramson, *Stability of Queueing Networks*, §3.1](https://doi.org/10.1214/08-PS137)) inside the high-priority subsystem. The bottom classes receive all the through jobs. Because they do not route back up, taking the Schur complement can hide the virtual station entirely.

## 1. Network and matrix

For $i=1,2$ write $\bar i=3-i$. At station $i$ there are three classes, in strictly decreasing priority
$$
                                T_i,\quad F_i,\quad L_i .
$$
Service is non-idling, head-of-line within class and **preemptive-resume** across classes, as in the source. There are independent Poisson external inputs of rates $p$ to each $F_i$ and $s$ to each $L_i$. The routes are
$$
                      F_i\longrightarrow T_{\bar i}\longrightarrow
                              L_{\bar i},\qquad L_1\longrightarrow L_2\longrightarrow\text{exit}.
$$
All service requirements are independent exponentials, independent of arrivals. The means for $T_i,F_i$ are $1,1/4$; the means for $L_1,L_2$ are $1/4,1/8$. In particular all unitized primitive laws are fixed mean-one exponentials with moments of every order. The routing matrix $P$ is nilpotent. Let
$$
        q=1-r/8,\qquad s=4q-6p,\qquad 0<r\le1 .
$$
Use three families:
$$
\begin{array}{c|c|c}
   &p&\text{outcome}\\ \hline
  \mathrm{I} & 1/2+r/16 &\text{unstable}\\
  \mathrm{II}& 1/2-r/16 &\text{stable without collapse}\\
  \mathrm{III}&(2/5)q &\text{stable with uniform integrability}.
\end{array}
$$
Even in I the smallest $s$ is $1/8$. The class traffic rates are $p$ at each nonbottom class and $p+s,2(p+s)$ at $L_1,L_2$. This gives physical load $p+p/4+(p+s)/4=q$ on both stations. External rates are affine in $r$ and service means constant. Thus (5.4)–(5.8) hold with $b=(1/8,1/8)$ and the limiting loads equal one, in addition to the primitive moment assumption.

The set $L$ of (5.15)–(5.18) consists of $L_1,L_2$ and $H$ contains **both** other classes on each station. In $L,H$ order, $P$ and the immediate-superior matrix $B$ have block forms
$$
 P=\begin{pmatrix}P_{LL}&0\\P_{HL}&P_{HH}\end{pmatrix},
 \qquad B=\begin{pmatrix}0&B_{LH}\\0&B_{HH}\end{pmatrix}.
$$
In particular $B_{L_i,F_i}=B_{F_i,T_i}=1$ and the other entries of $B$ are zero. The only nonzero entry of $P_{LL}$ is the $(1,2)$ entry, equal to one. Write $D_H$ for the high service-rate diagonal. Direct multiplication of $A=(I-P^\top)\operatorname{diag}(1/m)(I-B)$ gives
$$
 A_{LL}=J:=\begin{pmatrix}4&0\\-4&8\end{pmatrix},\quad A_{HL}=0,\quad
 A_{LH}=-JB_{LH}-P_{HL}^\top D_H(I-B_{HH}),\quad
 A_{HH}=(I-P_{HH}^\top)D_H(I-B_{HH}).
$$
Both $P_{HH}$ and $B_{HH}$ are nilpotent. Hence $A_{HH}$ is invertible and
$$
                        R=A_{LL}-A_{LH}A_{HH}^{-1}A_{HL}=J.
$$
This is completely $\mathcal S$. Tightness in Definition 4.2 is direct. Write $x_i$ for $x_{\{i\}}$, and likewise $x_{12}$. Taking the two equations (4.3) on the full set and using invertibility gives
$$
              x_{12}=x_{12}^{(1)}=x_{12}^{(2)}
                      =x_2^{(1)}=x_1^{(2)} .
$$
Row 1 for the singleton gives $x_1=x_1^{(1)}=1$. Row 2 for its singleton reads
$$
             -4b_1(x_{12}-x_2)+8b_2(1-x_2)=0.
$$
Both terms are nonnegative by monotonicity. Thus $x_{12}=x_2=1$ and all variables equal one. This direct check works for any positive $b$.

Finally the quadratic form in (5.19) is positive definite on all class coordinates: just the exponential service terms sum to a positive weighted sum of squared coordinates of $(I-P)\theta$, and $I-P$ is invertible. Restriction by (5.20) therefore gives positive definite $\Sigma$. Families I and II have identical limiting primitives and hence identical $\Sigma$ as well.

## 2. The virtual station and the lower bound

By exponential memorylessness the counts form a continuous-time Markov chain, with uniformly bounded total jump rate. From any state it has positive probability of reaching zero in a fixed positive time by a gap in external arrivals and sufficiently fast services, since all routes are finite. In particular there is one closed communicating class reachable from zero. No invariant probability can charge its complement: from each state in the complement the one-time-unit transition puts positive probability in the closed class, and there is no reverse flow. We address the residual-time formulation separately below.

Start empty. At most one of $T_1,T_2$ can be nonempty. If $T_i$ is nonempty, $F_i$ cannot be served, and the latter is the sole source of jobs to $T_{\bar i}$. Almost surely no two potential jumps coincide. This proves the assertion inductively throughout the closed class.

Set
$$
                N=Z_{F_1}+Z_{F_2}+Z_{T_1}+Z_{T_2}.
$$
It increases at rate $2p$, and decreases only on completion of a top job. On this class one common rate-one Poisson clock can drive top completions, counting a departure from $H$ when a top job is present. This gives the right generator, and hence the right law. Couple to an $M/M/1$ with arrival rate $2p$ and service rate one, using identical arrivals and every opportunity of this clock when its own queue is nonempty. With the comparison queue started at zero, its population is pathwise at most $N$. This follows event by event, including when both tops are empty but $N>0$.

In I the comparison queue diverges almost surely by the strong law, so no stationary count law exists. In II, once stability is proved, start the network in stationarity and let the comparison queue converge to equilibrium to obtain
$$
               \Pr(N\ge m)\ \ge\ (1-r/8)^m,\qquad m=0,1,\ldots.
$$
In particular for $x>0$
$$
             \liminf_{r\downarrow0}\Pr(rN>x)\ge e^{-x/8}.
$$
The scaled high vector therefore does not converge to zero in probability. Nor can the four class collections all satisfy the uniform integrability (5.12) of Assumption 5.4, since that would imply a uniform bound on $\mathbb E N$.

## 3. Positive recurrence for II and III

Here is a direct proof. For each fixed $r$ these cases have $2p<1$ and $q<1$. Consider the scaled chain, from any initial count vector of total size $n$, with time accelerated by $n$ and counts and cumulative service allocations divided by $n$. Every subsequential fluid limit has nonnegative absolutely continuous counts $f_i,t_i,l_i$ and allocation rates $u_{F_i},u_{T_i},u_{L_i}$ in $[0,1]$ with sum at most one per station. At almost every time,
$$
 \begin{aligned}
 f_i' &=p-4u_{F_i},\\
 t_i' &=4u_{F_{\bar i}}-u_{T_i},\\
 l_1' &=s+u_{T_1}-4u_{L_1},\\
 l_2' &=s+u_{T_2}+4u_{L_1}-8u_{L_2}.
 \end{aligned}                                                    \tag{1}
$$
If $t_i>0$ then $u_{T_i}=1$. If $f_i>0$ then $u_{T_i}+u_{F_i}=1$. If $l_i>0$ the station is fully used.

For precision, realize arrivals and potential services by independent unit Poisson processes with time arguments equal to rates times elapsed time or cumulative allocated time. On every bounded scaled interval the strong law makes each scaled process differ uniformly from its scaled argument by $o(1)$, since the arguments are bounded by a constant times $n$. Use the same driving processes for all $n$. The allocation functions are uniformly 1-Lipschitz, so successive subsequences have further uniformly convergent subsequences, with the initial vectors also converging after scaling. The balances give (1) in integral form. On intervals where a scaled limiting priority queue is bounded away from zero, the corresponding priority restriction holds eventually in the prelimit, proving the stated allocation rules. These arguments also apply along any convergent sequence of bounded rates.

Let $W=\sum_i(f_i+t_i)$. Whenever $W>0$, at regular times,
$$
                       u_{T_1}+u_{T_2}\ge1.
$$
This is immediate if a top fluid count is positive. Otherwise some $f_i>0$. A nonnegative differentiable function vanishing at an interior point has derivative zero there. Thus $t_{\bar i}'=0$ gives $u_{T_{\bar i}}=4u_{F_i}=4(1-u_{T_i})$, proving the inequality. Consequently $W'\le 2p-1$ on $\{W>0\}$, so the high subsystem drains by time $1/(1-2p)$ and then stays identically zero. This argument does not require exclusivity in the fluid limit.

Thereafter $u_{F_i}=p/4$ and $u_{T_i}=p$. Whenever $l_1>0$, (1) gives $l_1'=-4(1-q)$, so that queue drains and stays at zero. Then $4u_{L_1}=s+p$, and whenever $l_2>0$ we have $l_2'=-8(1-q)$. Thus all fluid limits are zero by a common finite time $T$ for the fixed rates: initial mass is one, and before each draining step the preceding bounded time and bounded right-hand sides in (1) bound the accumulated mass.

### From fluid drainage to stationarity and moment control

Write $Y$ for the total count and start at $Y(0)=n$. At $Tn$, the preceding compactness argument gives $Y(Tn)/n\to0$ uniformly in the initial state in probability. Indeed a sequence violating this has the same almost-sure subsequential argument just given. Over this interval $Y$ is bounded by $n$ plus the new external arrivals. Hence the scaled supremum has bounded fourth moment, so for all sufficiently large $n$,
$$
                 \mathbb E Y(Tn)^3\le n^3/2,\qquad
                 \mathbb E\int_0^{Tn}(1+Y(t)^2)\,dt\le C n^3.    \tag{2}
$$
Increase $T$ if needed to make it positive.

For clarity, sample successively after $Tn$ units when the current size is $n$ outside the finite exceptional set. Kill the sampled chain when it first hits that set. The expected cubed size, multiplied by the indicator of not yet being killed, at least halves each step, so the chain reaches the set almost surely and the expected integrated cost to that time is at most $2C n^3$. From the set try for zero over one unit of time; there is a uniformly positive chance of being zero at the end by the arrival-gap argument. Even if a trial fails, the unconditional expected cost of this trial plus the excursion back to the set is uniformly bounded by (2) and the bounded third moment of the size after one unit. Repetition gives finite expected time and cost to hit zero. Starting at zero, the first arrival has finite mean waiting time, after which the size is one. Thus the empty-to-empty regeneration cycle, including its initial holding time and requiring an arrival before return, has finite mean length and finite expected integrated cost. This proves existence and uniqueness of the stationary count law on the closed class.

In III apply the same argument to the autonomous four-class high subsystem alone, using $Y=N$. Its fluid draining time is bounded by five since $7/20\le p\le2/5$. All constants and the exceptional set in (2) can be chosen uniformly: the Poisson bounds are uniform, and any sequence of rates has a convergent subsequence in this interval to which the same drainage proof applies. The positive trial probability and cycle cost bound are also uniform. The mean cycle length is bounded below by the mean holding time at zero, $1/(2p)$. Dividing expected integrated squared size by expected cycle length proves $\sup_r\mathbb E N^2<\infty$ under its stationary law, which is also the high marginal of the full stationary law. This implies (5.12) for every high class in III.

## 4. The residual-time state of Assumption 5.3

The source's (3.14) includes external residual interarrival times and class residual services (the next service when the corresponding class is empty). In II and III take the stationary count law above and attach independent exponential residuals at the primitive rates. The joint law is invariant by memorylessness, including at preemptions. To see uniqueness, and to exclude a nonstandard stationary residual law in I, suppose any stationary augmented law exists. Each external arrival stream has infinitely many arrivals almost surely. Its class must complete infinitely many services almost surely: otherwise its count tends to infinity on an event of positive probability, which contradicts stationarity by applying Fatou's lemma to the indicators of counts above arbitrarily large levels. Following the routes gives the same conclusion for every other class.

Consequently, by a time finite almost surely, every initial residual has been replaced at least once. Conditional on the initial state and the history of arrivals and service completions up to a deterministic time $t$, on the event that all replacements have occurred, current residuals are independent exponentials at their primitive rates. Indeed each fresh draw is independent and the history for any still pending draw only requires survival through the already allocated time; service decisions depend on counts and ranks, not unused sizes. The same argument includes a sampled next service with no allocated time yet. The probability of incomplete replacement tends to zero. By stationarity the whole joint law therefore factors as its count marginal times the product of exponential residual laws. Its count law must be invariant for the count chain. This proves the asserted uniqueness in II and III for every $0<r\le1$, and nonexistence in I.

## 5. Variant without any outside arrivals to bottom classes

Even the two negative implications require no extra low-priority input. Keep the same routes, set $s=0$, and use only the two external streams to the $F$ classes. Take the same $p$ as in II and set the two bottom service means to $3/4$ and $3/8$. Then the physical loads are $2p=1-r/8$. For an unstable partner take the same $p$ as in I and means $3/4-r/2$ and $3/8-r/4$. Its physical loads are
$$
                 (1/2+r/16)(2-r/2)=1-r/8-r^2/32 .
$$
These are again admissible affine primitive parameters with identical critical data and positive $b=(1/8,1/8)$. The Schur complement uses the limiting means and is $J/3$, so the direct tightness verification is unchanged. The virtual-station comparison is unchanged. For the stable member use (1) with the bottom service rates replaced by $4/3$ and $8/3$; the bottom drift after the preceding classes drain is minus the corresponding rate times the physical slack. Hence the same stationarity proof applies, and the high-priority failure is unchanged.
