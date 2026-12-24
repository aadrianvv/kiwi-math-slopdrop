# Join the shortest queue: continuum many stationary regimes and failure of weak convergence

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

In [*Some open problems related to stability*, §2](https://arxiv.org/pdf/0909.0462#page=4), Foss asks about the number of stationary regimes, uniqueness requirements, and weak or total variation convergence under stationary ergodic input for two parallel queues with join-the-shortest-queue routing. We show that **continuum many distinct ergodic stationary regimes are possible**, even under exponentially mixing finite-state service input, and that **weak convergence can fail even from empty**, already for a bounded periodic input in stationary phase. The latter failure is visible in the total number of customers, not just a supplementary residual variable. We do not give a characterization of the extra assumptions guaranteeing uniqueness.

These are two identical unit-speed servers with separate FCFS queues. An arrival joins the queue of smaller customer count including customers in service, with a fresh independent fair coin for ties. The service requirement belongs to the arriving customer. Work at integer or real times is measured just before arrivals, after completions then due. The load condition is $\mathbb E\sigma<2\mathbb E t$ for stationary customer-indexed pairs of service requirements and subsequent gaps. Neither example uses routing to the shorter **workload**.

## 1. Maximal multiplicity, even with mixing input

There is one arrival per unit time. Take independent block lengths $L_j$ uniform on $\{10,11\}$ for $j\in\mathbb Z$ and use the stationary customer-indexed concatenation. In block $j$, the service requirements at integer offsets $0,\ldots,L_j-1$ are
$$
5/2,\quad 1/4,\quad L_{j+1},\quad 1/10,\ldots,1/10 .
$$
The look-ahead in this description defines dependence in the input, not a decision for a server. Equivalently a finite-state chain tracks $(L_j,L_{j+1},u)$, with $u$ the current offset. At the end of the block it shifts the lengths and samples a fresh next length. This chain is irreducible and aperiodic: all pairs of lengths are accessible at boundaries and constant pairs give cycles of lengths 10 and 11. Use its stationary law. Each valid triple has probability $1/(4\mathbb E L_j)$. Thus the input is stationary, ergodic and exponentially mixing. The mean service per arrival is
$$
\frac{5/2+1/4+\mathbb E L_j+(\mathbb E L_j-3)/10}{\mathbb E L_j}
=\frac{14}{10.5}<2.
$$

Fix any $w\in(1,2)$. At the start of block $j$ let the first server have a job with remaining service $w$ and one waiting job of size $L_j$, with the second server idle. Both initial arrivals are forced to the second server: the first queue still has two customers at offsets 0 and 1. At offset 2 it has only one customer (the waiting job started at $w$), while the second queue still has both. Thus the job of size $L_{j+1}$ goes to the first server. The first server's current service ends at $w+L_j$; the second clears by $11/4$. The subsequent small jobs all go to the idle second server, each finishing before the next arrival. At the next boundary the specified state is reproduced, now with waiting job $L_{j+1}$.

This defines a stationary ergodic regime for each $w$, as a function of the stationary chain; the waiting job at each boundary is exactly the one assigned in the preceding block. All routing choices are strict. The regimes are distinct even without server names: the customer arriving at offset 2 waits $L_j+w-2$, whereas all other waits are at most $3/2$. Thus the stationary waiting-time laws distinguish the continuum of parameters. This cardinality is maximal, since histories of finite lists of service requirements and residuals at integer indices form a standard Borel space and probability laws there are determined by a countable generating algebra.

## 2. Failure of weak convergence from empty

Repeat the following five phases with the initial phase uniform on $\{0,1,2,3,4\}$:
$$
\begin{array}{c|ccccc}
\text{phase}&0&1&2&3&4\\ \hline
\text{service}&1&5&2&2&8\\
\text{gap to next arrival}&3&1&2&1&3 .
\end{array}
$$
This input is stationary ergodic under the single-customer shift (a transitive finite rotation), with load $18/10<2$. The tie coins are independent of it and of one another.

A state $[a,b\mid c]$ means that one queue has residual service $a$ followed by a customer of size $b$, and the other has one customer with residual $c$. The queues may be interchanged in this notation. Use $\varnothing$ for an empty queue, $q_r=[\varnothing\mid r]$ and $e=[\varnothing\mid\varnothing]$. From a state at a phase append the new service to the shorter list (choose fairly at equal lengths), then deduct the phase gap from the front of **each** list, removing fully served jobs and applying excess to the next one until the gap or list is exhausted. This gives the next state exactly; relabeling the two queues preserves these transitions.

From the empty state at initial phase 0 or 1, the suffix beginning at phase 1 is
$$
e\ \longrightarrow\ q_4\ \longrightarrow\ q_2\ \longrightarrow\ [1\mid1]\ \longrightarrow\ q_6
$$
through the next phase 0; a phase-0 start first gives $e$ at phase 1. From initial phase 2 or 3 the suffix beginning at phase 3 is $e\to q_1\to q_5$, with a phase-2 start giving $e$ at phase 3. From initial phase 4 it is $e\to q_5$.

Here is the complete further transition table. Each row gives the state **before** the indicated phase and alternatives for the next arrival. Two distinct alternatives have probabilities $1/2,1/2$.

| Phase | Current | Next |
|---|---|---|
| 0 | $q_r,\ r=5,6,7$ | $q_{r-3}$ |
| 1 | $q_r,\ r=2,3,4$ | $[r-1\mid4]$ |
| 2 | $[1\mid4]$ | $[1\mid2]$ or $[\varnothing\mid2,2]$ |
| 2 | $[2\mid4]$ | $[2\mid2]$ or $[\varnothing\mid2,2]$ |
| 2 | $[3\mid4]$ | $[1,2\mid2]$ or $[1\mid2,2]$ |
| 3 | $[1\mid2]$ | $[1\mid2]$ or $[\varnothing\mid1,2]$ |
| 3 | $[2\mid2]$ or $[\varnothing\mid2,2]$ | $[1\mid1,2]$ |
| 3 | $[1,2\mid2]$ or $[1\mid2,2]$ | $[1,2\mid2]$ |
| 4 | $[1\mid2]$ | $q_6$ or $q_7$ |
| 4 | $[\varnothing\mid1,2]$ | $q_5$ |
| 4 | $[1\mid1,2]$ | $q_6$ |
| 4 | $[1,2\mid2]$ | $q_7$ |

Consequently the chain sampled at phase 0 has matrix in the order $q_5,q_6,q_7$
$$
\begin{pmatrix}
1/4&5/8&1/8\\
0&1&0\\
0&0&1
\end{pmatrix}.
$$
The two absorbing states correspond to two different closed cycles of phase laws. Starting from $q_5$, eventual absorption into $q_7$ has probability $(1/8)/(1-1/4)=1/6$.

Let $Z_n$ be the total number present immediately before arrival $n$, indexed from $n=0$ at the empty start. Once absorbed, the five successive totals from phase 0 are
$$
(1,1,2,2,3)\quad\text{in the }q_6\text{ regime},\qquad
(1,1,2,3,3)\quad\text{in the }q_7\text{ regime}.
$$
Thus the phase-4 contribution to the limiting probability of $Z_n=3$ is $1/5$ along every residue class. There is an additional contribution only when the current phase is 3 and the initial phase is in $\{2,3,4\}$. In those cases the additional limiting probability is $(1/5)(1/6)$. Explicitly,
$$
\lim_{k\to\infty}\mathbb P(Z_{5k+r}=3)
=\frac15+\frac1{30}\,\mathbf1_{\{r\in\{0,1,4\}\}} .
$$
This excludes weak convergence of the queue lengths, hence also total variation convergence. Randomizing the input phase makes the input stationary, but the eventual closed class retains information about that original phase.
