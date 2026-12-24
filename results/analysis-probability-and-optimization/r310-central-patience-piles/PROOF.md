# The uniform shape and a variance obstruction for patience-sorting piles

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r310.md)

The [uniform shape theorem](UNIFORM.md) gives the all-pile, all-prefix result and proves the 1993 local conjecture. This file proves the mean formula directly and rules out the variance order printed in 1999.

Read a uniform random permutation from left to right, placing each card on the first pile with larger top card or creating a new pile if necessary. Let $S_n(i)$ count the cards placed in pile $i$ (zero if absent). We equivalently use independent uniform labels on $(0,1)$, almost surely distinct.

**Theorem.** For every integer sequence $i=i_n\sim\theta\sqrt n$ with $0<\theta<2$,
$$
 \frac{\mathbb E S_n(i)}{\sqrt n}\longrightarrow
     \theta\log(2/\theta),\qquad
 \liminf_{n\to\infty}\frac{\operatorname{Var} S_n(i)}{\sqrt n}>0 .
$$
Thus the mean formula in [Aldous and Diaconis, *Bulletin of the AMS* 36 (1999), Conjecture 11, p. 427](https://www.stat.berkeley.edu/~aldous/Papers/me86.pdf#page=15) is true and the printed variance claim is false. The variance obstruction does not contradict a deterministic limiting shape after division by $\sqrt n$. The earlier [1993 notes, Conjecture 16, p. 23](https://www.stat.berkeley.edu/~aldous/Research/OP/patience.pdf#page=23) ask for $L^1$ convergence instead. We keep that statement separate.

## 1. Stationary pile-top gaps

Put a unit-rate Poisson process on space-time $(0,\infty)^2$, interpreting space as a label. At time $t>0$ define $P_j(t)$ to be the least right endpoint of an increasing space-time chain of length $j$ among points up to time $t$. More explicitly this is the least terminal label, with both time and label strictly increasing along a chain. Set $P_0=0$. Each fixed finite number of these positions is almost surely finite: increasing chains exist in sufficiently wide rectangles by using ordered disjoint time slices with increasing spatial intervals. The minimum is attained by local finiteness. On any bounded interval of labels the finite patience algorithm gives precisely these pile tops up to the right boundary. Indeed a new label between tops $j-1$ and $j$ extends a chain of length $j-1$ but none of length $j$, improving just the $j$th minimum. Points to the right of that interval do not affect it.

Consequently
$$
 X_j(s)=e^s P_j(e^s),\qquad G_j(s)=X_j(s)-X_{j-1}(s)
$$
are stationary in logarithmic time $s$. This follows by the area-preserving map scaling labels and times by reciprocal factors. Write $X_j,G_j$ for their one-time laws, jointly at $s=0$. The classical longest increasing subsequence law of large numbers for a uniform permutation, $L_m/\sqrt m\to2$ in probability (see [Aldous–Diaconis, Theorem 2](https://www.stat.berkeley.edu/~aldous/Papers/me86.pdf)), also applies with Poisson sample size tending to infinity. Thus
$$
 X_j/j^2\ \longrightarrow\ 1/4\quad\text{in probability},
 \qquad \mathbb E X_j\sim j^2/4 .
 \tag{1}
$$
In fact $\{X_j\le x\}$ is the event that the rectangle of area $x$ has a chain of length $j$. For uniform integrability at $x=u j^2$, place $2j$ disjoint ordered diagonal rectangles, each of area $u/4$, in it by dividing each side equally into $2j$ parts. At least $j$ rectangles must be empty if $X_j>x$, giving probability at most $(4e^{-u/4})^j$. This also bounds all fixed moments of $X_j/j^2$.

In the scaled coordinates the drift is $\dot X_j=X_j$ and the new point intensity is $dx\,ds$. The gaps drift at their own speeds and have the following exchange rule: at site $j$, with intensity $dv\,ds$ for $0<v<G_j$, reset the gap to $v$ and transfer $G_j-v$ to site $j+1$. For a finite prefix the last transfer leaves the system. One can use independent rate-one Poisson drivers in the $(v,s)$ plane at the different sites, since conditional on the state this gives exactly the rates and jump laws of the original spatial construction. On bounded time intervals the sum of any finite prefix grows at most exponentially from its initial value, ensuring non-explosion. Stationarity applied to $X_j$ gives the useful identity
$$
 \mathbb E G_j^2=2\mathbb E X_j.
 \tag{2}
$$
Indeed, the drift of $X_j$ is $X_j$ and the mean jump loss per unit time is $\int_0^{G_j}(G_j-v)\,dv=G_j^2/2$. Integrability follows from the moment and prefix bounds above.

**Monotonicity.** The joint gap law is stochastically increasing under a shift to the right, in the coordinatewise order on every finite window. In fact a mark $v$ changes a site's mass $g$ to $\min(g,v)$ and transfers $(g-v)_+$, both increasing functions of $g$. Run an $(m+1)$-site process initially with all gaps one, and an $m$-site process also with all gaps one. Give the latter the drivers of sites $2,\ldots,m+1$ of the former. The extra input from site 1 can only increase the shifted vector, so it dominates for all times.

To pass to stationarity, any two positive finite initial configurations of the same length couple in finite time under the same spatial Poisson marks. In coordinates $e^{-s}X_j(s)$, positions are constant between jumps. Below a level smaller than both initial minima, both restricted lists start empty and evolve identically: a mark replaces the first larger element of the list or, if none and the list is not full, appends the mark. Eventually the list fills because there is almost surely an increasing sequence of $m$ marks there, using successive increasing spatial subintervals in chronological order (the intensity is $e^s\,du\,ds$). After the $r$th such mark at least $r$ positions are at most its label, since earlier positions can only decrease. Taking one initial configuration stationary proves convergence in law from the deterministic starts. This gives the asserted stochastic order.

In particular $\mu_j=\mathbb E G_j$ is nondecreasing. As $\sum_{\ell=1}^j\mu_\ell=\mathbb E X_j\sim j^2/4$, we obtain
$$
 \mu_j\sim j/2 .
 \tag{3}
$$
For clarity, sandwich $\mu_j$ by the backward and forward difference quotients of $\mathbb E X_j$ over $\lfloor\varepsilon j\rfloor$ indices, divide by $j$, use (1) and then let $\varepsilon\downarrow0$.

## 2. From gaps to the mean

For a Poisson sample size $N(t)$ with mean $t$, use the input in the unit label interval until time $t$. Its $i$th pile receives new labels at rate $(P_i(u)\wedge1)-(P_{i-1}(u)\wedge1)$ at time $u$, using left limits. Therefore
$$
 \mathbb E S_{N(t)}(i)=
 \int_0^t \mathbb E\big[(X_i\wedge u)-(X_{i-1}\wedge u)\big]\,\frac{du}{u}.
 \tag{4}
$$
Take $i\to\infty$ and $t/i^2\to b>1/4$. The portion $u\le i^2/16$ is negligible: it is bounded by
$$
 \frac{i^2}{16}\Pr(X_{i-1}\le i^2/16)
 \ \le\ \frac{i^2}{16}\frac{(i^2/16)^{i-1}}{((i-1)!)^2}=o(1),
$$
by the expected number of increasing chains and $e^2<16$. On the rest set $u=i^2 v$. The expected difference in (4), divided by $i$, converges for each $v\ne1/4$ to $\frac12\mathbf1_{\{v>1/4\}}$: both endpoints divided by $i^2$ tend to $1/4$ in probability by (1), the gap divided by $i$ has bounded second moment by (2), and its mean tends to $1/2$ by (3). The integrand is dominated on compact $v$-intervals away from zero by (3). Thus
$$
 \mathbb E S_{N(t)}(i)/i\ \longrightarrow\ \tfrac12\log(4b).
$$
For the fixed-size model use the same iid stream, independent of sample counts. The pile count is nondecreasing in the number of cards. Sandwich $n$ between Poisson counts of means $n\pm n^{3/4}$, failing with probability $\exp(-\Omega(\sqrt n))$ by the Poisson tail bound. The expectation errors are negligible by Cauchy–Schwarz and $S_m(i)\le m$. Here $b=1/\theta^2$, proving the mean assertion.

## 3. A general fixed-size variance lower bound

We now work exclusively with $n$ independent uniform labels. The following argument applies to **any** sequence of indices $i\ge2$ for which $\mathbb E S_n(i)\ge \beta\sqrt n$ eventually, with fixed $\beta>0$. We prove a lower bound $c_\beta\sqrt n$ on the variance.

After $t$ cards denote the top of pile $j$ by $B_j(t)$, using 1 for every missing pile and $B_0=0$. Write $g_j(t)=B_j(t)-B_{j-1}(t)$. The next card is assigned to pile $j$ with probability $g_j(t)$, and the conditional expected drop of its top is $g_j(t)^2/2$. Consequently for every $j$,
$$
 \sum_{t=0}^{n-1}\mathbb E g_j(t)^2\le2,\qquad
 \sum_{t=0}^{n-1}\mathbb E g_j(t)=\mathbb E S_n(j)\le\sqrt{2n}.
 \tag{5}
$$
Take $a=\beta/4$, $b=8/\beta$. Call a start $t$ good if
$$
 a/\sqrt n\le g_i(t)\le b/\sqrt n .
$$
The smaller gaps together contribute at most $a\sqrt n$ to the sum of expected gaps and the larger ones at most $2\sqrt n/b$ by (5). Hence
$$
 \sum_{t=0}^{n-1}\Pr(t\text{ good})\ge \kappa n,\qquad
 \kappa=\frac{\beta}{2b}>0 .
 \tag{6}
$$

Choose a fixed small $\eta>0$ with $2b\eta\le\log 2$ and $2\sqrt2\,\eta<\kappa/4$. Let $L=\lfloor\eta\sqrt n\rfloor$. For $0\le t\le n-L$, consider the next $L$ cards. Conditional on the history $\mathcal F_t$ at a good start, put $A=B_{i-1}(t)$, $B=B_i(t)$ and $g=B-A$. Require exactly five of these cards to fall in $(A,B)$, and in order require their relative positions $(u-A)/g$ to lie in the following intervals, all endpoints divided by 100:
$$
 (45,50),\quad (80,85),\quad (30,35)\ \text{or}\ (65,70),\quad
 (10,15),\quad (20,25).
 \tag{7}
$$
This pattern has conditional probability
$$
 \binom L5 g^5(1-g)^{L-5}\, 2(1/20)^5 \ \ge\ p_0>0
$$
uniformly at all good starts for sufficiently large $n$, since $Lg$ is bounded above and bounded away from zero. The remaining labels are iid outside $(A,B)$, conditional on their positions.

We additionally require that the top of pile $i-1$ does not change during the block. The prefix of piles through $i-1$ is autonomous: all five distinguished labels exceed its initial last top, which cannot increase. Thus the extra condition depends only on the outside labels, not on the choice in the third slot of (7). To control it without any unjustified conditional independence, let
$$
 q_t=\Pr(\text{pile }i-1\text{ receives a card in the next }L
                  \text{ steps}\mid\mathcal F_t).
$$
Given (7) and the five locations, the probability of violating the extra condition is at most
$$
 (1-g)^{-(L-5)} q_t\le 2q_t.
$$
Indeed, it is the failure probability in $L-5$ fresh steps conditional on avoiding $(A,B)$, and the unconditional failure probability in $L-5$ steps is at most $q_t$. The last inequality uses $-\log(1-g)\le2g$ for large $n$. Let $H_t$ be the event of a good start, the five-card pattern and the extra condition together. By (5)–(6),
$$
 \begin{aligned}
 \sum_{t=0}^{n-L}\Pr(H_t)
 &\ge p_0\left(\kappa n-L-2\sum_{t=0}^{n-L}\mathbb E q_t\right)\\
 &\ge p_0\big(\kappa n-L-2L\sqrt{2n}\big)
 \ \ge\ \tfrac12 p_0\kappa n
 \end{aligned}
 \tag{8}
$$
for large $n$. Here each actual receipt by pile $i-1$ is counted in at most $L$ windows. The bound is averaged over starts, not a purported uniform bound conditional on every arrangement of neighboring tops.

If one prefers a uniform conditional bound, restrict to good starts with $q_t\le 1/4$. The sum of their probabilities is at least $\kappa n-L-4L\sqrt{2n}\ge\kappa n/3$ for large $n$, and the conditional probability of (7) and the extra condition is then at least $p_0/2$.

### Exact restoration

On $H_t$, outside labels below $A$ act only on earlier piles because the top $A$ stays fixed. Outside labels above $B$ do not act on pile $i$ and cannot act on either $i$ or $i+1$ once the second distinguished card is placed. Up to that moment the two choices for the third card have identical histories. In the relative coordinates of (7), the first distinguished label $c$ moves pile $i$ to $c$; the second $d>c$ moves pile $i+1$ to $d$, since its previous top was at least $B$. The same conclusions hold if one or both piles were missing. The third label moves pile $i$ in the low case, and pile $i+1$ in the high case. The fourth label moves pile $i$ in both cases. The fifth lies above the fourth and below both possible tops of pile $i+1$, so moves pile $i+1$ in both cases. Thus **the entire vector of pile tops is identical at the end of the block**, but the contribution to $S_n(i)$ is 3 versus 2. Intervening outside labels do not affect this argument. The two branches are exchanged by translating the third relative position by $35/100$ in the appropriate direction; this preserves probability and the event $H_t$.

### Variance accumulation

By averaging (8) over residue classes modulo $L$, fix a deterministic disjoint family of blocks with
$$
 \sum_{t\ \mathrm{selected}}\Pr(H_t)\ge p_0\kappa n/(2L).
$$
There is no need to assume independent blocks of pile dynamics. Write $M_t=\mathbb E[S_n(i)\mid\mathcal F_t]$. Within a selected block, the two patterns just paired have identical future expected contributions by restoration and independence of future cards. Consequently their values of $M_{t+L}$ differ by one, while $M_t$ is unchanged. For any two reals differing by one their mean squared distance from a common center is at least $1/4$. Pairing the two branches conditionally on the prefix yields
$$
 \mathbb E (M_{t+L}-M_t)^2\ \ge\ \Pr(H_t)/4 .
$$
Martingale increments on disjoint deterministic intervals are orthogonal. Hence
$$
 \operatorname{Var} S_n(i)\ \ge\ \frac{p_0\kappa n}{8L}
    \ \ge\ \frac{p_0\kappa}{8\eta}\sqrt n .
$$
Equivalently, all successful blocks can have their binary choices hidden simultaneously. The measure-preserving flips commute on these disjoint blocks because each restores the entire state used to decide success in any later block. They preserve the set of successes. Every pattern of signs therefore has equal conditional weight given the orbit of these flips. The martingale argument does not require this stronger independence observation.

The positive mean constant in §2 allows any fixed $\beta<\theta\log(2/\theta)$ with $\beta>0$, completing the proof.

## Reviewed companion from the December campaign

Full cold-read valid new fixed-left-pile multivariate functional CLT with positive-definite covariance, distinct from central profile. Clock transformation s→log s yields stationary rain, old configurations recovered under cutoff with exp tail, past deletion yields exponentially small disagreement and strong mixing. DMR theorem moment/mixing assumptions hold. Optional-box/reset coupling with unrevealed independent Bernoulli flags gives strictly positive variance in any direction. Strip/full rain eventual agreement and exponential log-clock error transfer path limit and covariance. Prior Aldous–Diaconis scalar CLTs and means explicitly credited, not new stationary marginal. See [aldous-diaconis-left-pile-functional-clt](supporting/aldous-diaconis-left-pile-functional-clt.md).
