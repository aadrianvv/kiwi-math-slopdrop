# A larger increasing subsequence for the simple random walk

Let $L_n$ be the longest weakly increasing subsequence length among the first $n$ positions of the simple symmetric walk on $\mathbb Z$. There are absolute constants $c,p>0$ such that, for all sufficiently large $n$,
$$
 \mathbf P\left\{L_n\ge c\sqrt n
    \left(\frac{\log n}{\log\log n}\right)^{3/2}\right\}\ge p.
 \tag{1}
$$
In particular $L_n/(\sqrt n\log n)\to\infty$ in probability by applying (1) to $\lfloor\log\log n\rfloor$ disjoint blocks of increments.

## 1. The ordered forest

Use $m$ independent ordered Galton–Watson trees with offspring law $\mathbf P\{j\}=2^{-j-1}$, $j\ge0$, with the roots at depth zero. For $w\ge1$ let $F(m,w)$ denote the expected maximum number of vertices of depths $0,\ldots,w-1$ that can be taken in depth-first preorder with weakly increasing depths, traversing the trees consecutively. Always $F(m,w)\ge m$. We will sometimes bound the score itself by a deterministic cap.

A node with parameters $(m,w)$ of our recursive construction has density $D=m/w$. We prove a splitting lemma for $D\ge D_0$, an absolute constant chosen sufficiently large. Choose a large absolute $A$ first and let $k$ be the least power of two at least $AD^{1/3}$. Suppose $k\mid w$ and write $a=w/k$. There is a random split into $k$ successive subproblems $(m_i,a)$ with these properties.

1. For a successful split, conditional on the splitting data (including all $m_i$), the subforests used in these problems have the required independent laws. The resulting sequences concatenate. On failure take $m_i=0$ for all $i$.
2. Writing $X=m_I/a$ for $I$ uniform in $\{1,\ldots,k\}$ independent of the split,
$$
 \mathbf P\{\text{failure}\}\le D^{-10},\qquad
 \tfrac12D\le X\le 2D\quad\text{on success},
 \tag{2}
$$
$$
 \mathbf E(X-D)\ge c_0\sqrt{D/k},\qquad
 \mathbf E(X-D)^2\le C_0(D^2/k^2+D\log k).
 \tag{3}
$$
Here $c_0,C_0$ are absolute, independent of $A$.

## 2. Two possible schedules

Partition depths into segments of $a$ generations. At the start of segment $i$, we have $N_i$ active roots, initially $N_1=m$. Number them from the end of their traversal order. Reserve roots $1,\ldots,b_i$ for the future, allocating the earlier roots $b_i+1,\ldots,N_i$ to the present subproblem. Continue with the descendants at distance $a$ of reserved roots, in the same traversal order. These descendants occur later in preorder than every vertex of the present subproblem. This explains the concatenation. Crucially, a suffix of roots has descendants forming a suffix at the next depth.

At each segment start we have an independent infinite row of fresh ordered trees down to distance $a$, indexed from the end. Use these for *all* the roots at this depth in the original forest, padding the row with independent extra trees. This samples the original forest correctly since all preceding rows determine the number of roots needed. Active roots always form a suffix of original roots. Thus both schedules below can use these same rows. Write $Z_{ij}$ for the number of descendants at distance $a$ of tree $j$ in row $i$, and $Y_{ij}=Z_{ij}-1$.

For $s\in\{+1,-1\}$ (slow and fast, respectively) put
$$
 r_i^s=1-i/k+s\,\frac{16}{k}\min(i/k,1-i/k),\quad 0\le i\le k.
$$
For each schedule separately, suppress the superscript and put
$$
 q_i=r_i/r_{i-1},\quad b_i=\lfloor q_i N_i\rfloor,\quad
 m_i=N_i-b_i,\quad N_{i+1}=\sum_{j=1}^{b_i} Z_{ij}.
$$
Then $N_{k+1}=0$. Define
$$
 U_s=\sum_{i=1}^k\sum_{j=1}^{b_i^s}Y_{ij},
 \qquad \sum_i m_i^s=m+U_s. \tag{4}
$$
Call schedule $s$ good when all $|N_i^s-mr_{i-1}^s|\le m/(100k)$.

For $k/3\le i\le 2k/3$ take a deterministic band of ranks
$$
 B_i=\{j\in\mathbb N: m(1-i/k)<j\le m(1-i/k)+m/k\},
$$
and take $B_i=\varnothing$ elsewhere. For good slow schedules $B_i\subseteq[1,b_i^+]$, and for good fast schedules $B_i\subseteq(N_i^-,\infty)$. Indeed the displacement of the profile in the middle exceeds $4m/k$ for large $k$, exceeding the errors including rounding and the change of index by one.

Put $Q=\sum_i\sum_{j\in B_i}Y_{ij}$. Choose slow if $Q>0$, fast otherwise. Declare failure if the **chosen** schedule is not good. To see the asserted freshness, fix a schedule and a good sequence of integers $(N_i)$ for it. The event that this is the chosen schedule with these counts is determined by the reserved trees $j\le b_i$ and band trees $j\in B_i$ in each row. Neither set intersects the allocated trees $b_i<j\le N_i$. Their original independent laws therefore hold conditionally. No conditioning on the counts or goodness of the other schedule is used.

## 3. Estimates for the split

The offspring generating function $1/(2-z)$ iterated $a$ times equals $1-(1-z)/(1+a(1-z))$. Thus $\mathbf E Y_{ij}=0$, $\mathbf E Y_{ij}^2=2a$, and
$$
 \log\mathbf E e^{\lambda Y_{ij}}\le C a\lambda^2\quad(|\lambda|\le c/a),
 \qquad \mathbf E Y_{ij}^4\le C a^3.
$$
Indeed $Z_{ij}$ is zero except with probability $1/(1+a)$, when it has the positive geometric law of mean $1+a$. These estimates follow by summing the geometric series or Taylor expansion with $\mathbf E[Y_{ij}^2e^{c|Y_{ij}|/a}]\le Ca$.

For either schedule put $E_i=N_i-mr_{i-1}$ and $W_i=\sum_{j\le b_i}Y_{ij}$. Then
$$
 E_{i+1}=q_i E_i+W_i+e_i,\qquad -1\le e_i\le0.
$$
The $W_i$ are martingale differences with second moments $2a\mathbf E b_i\le 2am$ by $\mathbf E N_i\le mr_{i-1}$. In particular $\mathbf E U_s^2\le2wm$. For each $i$, $E_i$ is a sum of the $W_j$ for $j<i$ with deterministic coefficients $r_{i-1}/r_j\le1$, up to error $k$. Stopping the differences after the first violation of goodness (set $W_j$ to zero whenever a violation has already occurred up to and including $N_j$), their conditional log moment generating functions are bounded by $Cma\lambda^2$ for $|\lambda|\le c/a$, since $b_j\le2m$ before stopping. At the first violating $i$ this stopped sum still represents $E_i$ up to $k$. As $k=o(m/k)$, exponential Markov with $|\lambda|=c'/(kw)$ and a union bound give
$$
 \mathbf P\{s\text{ bad}\}\le 2k\exp(-c''D/k^2)\le D^{-12}.
 \tag{5}
$$
The last inequality holds for all large $D$ after fixing $A$.

On goodness, $m_i=m(r_{i-1}-r_i)+(1-q_i)E_i-e_i$, with $k(r_{i-1}-r_i)=1+O(1/k)$. This gives (2). For the second moment use
$$
 \mathbf E E_i^2\le C\left(k^2+am\sum_{j<i}(r_{i-1}/r_j)^2\right)
 \le C(k^2+am(k-i+1)),
$$
since $r_j\asymp(k-j)/k$. Also $1-q_i\ll1/(k-i+1)$. Thus for either fixed schedule
$$
 \frac1k\sum_i\mathbf E(m_i/a-D)^2
 \ll D^2/k^2+1+\frac{k^2+am\log k}{ka^2}
 \ll D^2/k^2+D\log k.
$$
Sum these bounds for both schedules and add $2D^2 D^{-12}$ for failure.

To prove the mean gain, let $\widetilde U_+$ use the same $b_i^+$ as $U_+$ but include all band ranks as well, taking the union in each row. Let $\widetilde U_-$ omit all band ranks from $U_-$. These modifications agree with the originals on goodness, and cost at most $O(\sqrt{wm}D^{-6})$ each in $L^1$ by (5), Cauchy–Schwarz and the second moment bound $O(wm)$ for the modifications (again by row independence and predictability of the rank sets). Conditional on all band trees, the remaining row variables still have mean zero independently of previous rows. Hence
$$
 \mathbf E(\widetilde U_+\mid\text{bands})=Q,\qquad
 \mathbf E(\widetilde U_-\mid\text{bands})=0.
$$
There are $\asymp m$ band trees, so $\mathbf E Q^2\asymp ma$, $\mathbf E Q^4\ll (ma)^2$ by independence and $m\ge a$. Therefore $\mathbf E Q_+=\tfrac12\mathbf E|Q|\gtrsim\sqrt{ma}$ by Hölder. From (4), discarding the failed outcome costs at most $O(mD^{-12}+\sqrt{wm}D^{-6})$ in expectation. We conclude
$$
 \mathbf E X-D\ge w^{-1}(\mathbf E Q_+-O(mD^{-12}+\sqrt{wm}D^{-6}))
 \gtrsim\sqrt{D/k},
$$
as claimed.

## 4. Iteration

Write $d=D_0$ and choose $A$ sufficiently large, then $d$ sufficiently large. For all $D\ge d$ the split obeys
$$
 \mathbf E X^{2/3}\ge D^{2/3}+c_1,\qquad
 \mathbf E\frac1{\max(d,X)}\le\frac1D.
 \tag{6}
$$
Indeed Taylor expansion on $[D/2,2D]$ gives a gain at least $cD^{-1/3}\sqrt{D/k}$ in the first estimate and a decrease at least $cD^{-2}\sqrt{D/k}$ in the second before the quadratic error. For the inverse use $1/\max(d,x)\le1/x$ on this interval. In either case the ratio of the quadratic error to the linear gain is at most
$$
 C\frac{D/k^2+\log k}{\sqrt{D/k}}\le C A^{-3/2}+o_D(1).
$$
The exceptional value $X=0$ contributes an additional error bounded by $C(D^{2/3}+1)D^{-10}$ in the two estimates, which is negligible. The first linear gain is bounded below by a positive constant depending on $A$.

Start with $w$ a large power of two, $m=\lceil4d\rceil w$ and
$$
 t=\left\lfloor\frac{\log w}{4\log\log w}\right\rfloor,\qquad M=t^{3/2}.
$$
Split recursively for $t$ rounds, freezing whenever $D<d$ or $D\ge M$, and take just the roots at terminal nodes. At any split $k\le2A\sqrt t$, so $(2A\sqrt t)^t\le w$ for large $w$ and all required divisions are exact. All final densities are at most $2M$, hence the total score is at most $2Mw$.

Follow a uniform random spatial position among the $w$ generations, independently of the forest. The density $D_j$ of its current node evolves by the preceding split law, with frozen states absorbing, by conditional freshness at every split. Conditional on the full construction the mean terminal density over the position equals the score divided by $w$. By (6), the probability of reaching $D<d$ is at most $1/4$. If the probability of reaching $D\ge M$ is at least $1/4$ then $\mathbf E D_t\ge M/4$. Otherwise at each step the probability of being active is at least $1/2$, so $\mathbf E D_t^{2/3}\ge c_1t/2$ and $\mathbf E D_t\gtrsim M$ by Jensen. In particular with absolute positive probability the score is at least $cMw$, using its deterministic upper bound.

## 5. Returning to the walk

The first $m$ positive excursions from zero form precisely such a forest. Record a vertex for each up-step from level $j\ge0$ to $j+1$ during those excursions, with depth $j$. Its children are the up-steps out of $j+1$ before its matching return. By the strong Markov property their count is geometric with parameter $1/2$ on the nonnegative integers and the subexcursions are independent. Equivalently, independent fair coins at each successive visit to a vertex decide whether to start a new child or to return to its parent. The order of up-steps is preorder, and their starting positions give exactly the required weakly increasing sequence.

The time $T_m$ of completion of these excursions obeys $\mathbf P(T_m>n)\le C m/\sqrt n$. Indeed the expected number of excursions needed is $2m$ and the durations are independent of their signs. The first return time $T$ has $\mathbf P(T>2r)=\binom{2r}{r}4^{-r}$ by reflection, giving $\mathbf E(T\wedge n)\ll\sqrt n$. Markov's inequality for the sum of truncated durations proves the bound. Take $w$ the largest power of two below $\eta\sqrt n$ for a sufficiently small fixed $\eta>0$. The probability lost is then less than half the positive probability obtained in §4. This gives (1).
