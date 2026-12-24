# When the one-block density sum suffices for a Behrend sequence

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

This treats a different spacing regime from the [regular short-block criterion](PACKING.md).

Write $M(A)$ for the positive multiples of the elements of $A\subseteq\mathbb Z_{>1}$. A sequence is Behrend if $M(A)$ has density one. Let
$$
A=\bigcup_j A_j,\quad A_j=(T_j,T_jH_j]\cap\mathbb Z_{>1},\qquad
x_j=\log T_j,\quad h_j=\log H_j,\quad b=\log 2,\quad
\delta=1-\frac{1+\log b}{b}.
$$
All logs are natural unless a base is indicated. Assume $x_j\to\infty$ and, for all large $j$,
$$
0<h_j\le x_j,\qquad x_{j+1}\ge c x_j \quad\text{for a fixed } c>1. \tag{1}
$$

**Theorem.** Under (1) the following are equivalent:
1. $A$ is Behrend.
2. $\sum_j dM(A_j)=\infty$, where $d$ denotes natural density.
3. Writing $u_j=h_j/x_j$, one has
$$
\sum_j p_j=\infty,\qquad p_j=\frac{u_j^\delta}{(1+\log(1/u_j))^{3/2}}. \tag{2}
$$
4. The squarefree elements of $A$ form a Behrend sequence.

The logarithmic gaps in (1) need not grow beyond the fixed ratio $c$, and the widths are not assumed monotone. The one-block estimate by itself does not give sufficiency: hitting two nearby blocks can involve almost the same prime coordinates. We enforce a one-sided bound on the partial counts of primes in each window. This simultaneously controls collisions of subset sums and the cost of overlaps between different windows.

**Comparison.** [Hall and Tenenbaum, *On Behrend sequences*, Math. Proc. Cambridge Philos. Soc. 112 (1992), 467–482, Theorem 3, its corollary and (1.21)](https://tenenb.perso.math.cnrs.fr/PPP/Behrend.pdf#page=5) give a sufficient condition using the power $\delta+\varepsilon$ and a separation involving the widths themselves. Their separation implies a fixed ratio in (1) since $h_j\le x_j$. They discuss the possible sufficiency of (2) in its density formulation for large blocks. Here for
$$
x_j=e^j,\qquad h_j=e^j j^{-1/\delta}(\log j)^t
$$
the answer is yes exactly for $t\ge1/(2\delta)$, including equality. Indeed the terms in (2) are comparable to $j^{-1}(\log j)^{t\delta-3/2}$. In particular at $t=0$ the answer to the equality case of their $E_\lambda$ conjecture is negative, contrary to the conjecture following their corollary. This negative conclusion is already an immediate consequence of Ford's later one-block upper estimate. The substantive direction here is sufficiency, including at the corrected boundary. Tenenbaum’s [later survey, Theorem 4](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf#page=17) still reports a pseudo-criterion with strict exponents and stronger spacing. No unrestricted criterion without (1) is claimed.

## 1. Necessary condition and the probability space

Take independent geometric prime exponents $V_p$ with $\Pr(V_p\ge a)=p^{-a}$ for integers $a\ge0$. Say that an integer is available if each of its prime exponents is at most the corresponding $V_p$. For a finite set, the probability that some member is available equals the density of its multiples, by CRT. For any set, this probability is the lower density of its multiples by increasing finite approximation and the [Davenport–Erdős theorem, as stated in Hall and Tenenbaum, (1.3)](https://tenenb.perso.math.cnrs.fr/PPP/Behrend.pdf#page=1).

If the series in condition 2 converges, a tail of blocks has total hit probability less than $1/2$ by the union bound. Force all prime coordinates in the finitely many earlier blocks to zero. This conditioning has positive probability and cannot decrease the tail avoidance probability, by independence and monotonicity. Thus the probability of no hit at all is positive, proving $1\Rightarrow2$.

By [Ford, *The distribution of integers with a divisor in a given interval*, Ann. of Math. 168 (2008), 367–433, Theorem 1(v)](https://arxiv.org/pdf/math/0401223#page=5), $dM(A_j)\asymp p_j$ when $b\le h_j\le x_j$ and $j$ is large. Indeed take $y=T_j,z=T_jH_j$ in the range $2y\le z\le y^2$ and send the counting cutoff to infinity for each fixed $j$. For $h_j<b$, enlarge to width $b$: both $dM(A_j)$ and $p_j$ are then $O(x_j^{-\delta})$, summable by (1). This proves $2\Leftrightarrow3$. Since $4\Rightarrow1$ is immediate, it remains to show $3\Rightarrow4$.

We need only the marks $1_{\{V_p>0\}}$, which may be realized by taking independent Poisson counts $N_p$ of means
$$
\lambda_p=-\log(1-1/p)
$$
and marking a prime if $N_p>0$. Use shells $2^k<\log p\le2^{k+1}$ for positive integers $k$. The shell counts $Z_k$ are independent Poisson variables of means $b+O(2^{-k})$, since
$$
\sum_{p\le e^v}\lambda_p=\log v+C_0+O(1/v)\qquad(v\ge2) \tag{3}
$$
by Mertens' theorem. Couple these to i.i.d. Poisson variables of mean $b$ using a common Poisson part of the smaller mean and independent excess counts. The total expected excess is finite, so the two count sequences agree eventually almost surely. Conditional on the actual shell counts, the labels of the points in each shell can be sampled independently with probabilities proportional to $\lambda_p$, independently also across shells. Almost surely only finitely many primes have $N_p\ge2$ since $\sum_p\lambda_p^2<\infty$.

## 2. A controlled bridge of Poisson counts

For $n$ independent Poisson variables $W_1,\ldots,W_n$ of mean $b$, put $D_s=s-\sum_{t\le s}W_t$, $D_0=0$. We claim that for an absolute $C\ge1$ the event
$$
D_s\ge0\ (0\le s\le n),\quad D_n=0,\qquad
\sum_{s=0}^n 2^{-D_s}\le C,\qquad
\sum_{s=1}^n W_s2^{s-n}\le C \tag{4}
$$
has probability comparable to $2^{-\delta n}(1+n)^{-3/2}$, uniformly in $n\ge1$.

On $\sum_t W_t=n$ the likelihood relative to independent Poisson variables of mean **one** is $e^{n(1-b+\log b)}=2^{-\delta n}$. Work under this mean-one law for the remainder of this section. Call the first two constraints in (4) the bridge. For $d\ge0$ an integer, the probability of staying nonnegative for $m$ steps and ending at $d$, starting from zero, is
$$
P_m(d)= e\,\frac{d+1}{m+1}\Pr(\operatorname{Pois}(m+1)=m-d). \tag{5}
$$
Indeed prepend a $+1$ step (probability $e^{-1}$) to make the path strictly positive at positive times. Any such path has that first step. For a string of $r$ integer steps bounded above by one with positive total $q$, exactly $q$ of the $r$ cyclic starts give a strictly positive path, counting positions. To see this extend the partial-sum path periodically with drift $q$. It visits each integer level, since the steps are at most one and the path goes from $-\infty$ to $+\infty$. The desired cut times are precisely the last visits to their respective levels: after a last visit the walk must stay above the level; positivity for the next full period implies positivity relative to the cut forever. Last visits recur shifted by $r$ when the level is shifted by $q$, giving the count. Cyclic symmetry proves (5).

Consequently
$$
P_n(0)\asymp (n+1)^{-3/2},\qquad
P_m(d)\ll(d+1)(m+1)^{-3/2},\quad
\sum_{d\ge0}P_m(d)\ll(m+1)^{-1/2}.
$$
These follow from Stirling and, in the last bound, the first absolute centered moment in (5). Survival from height $d$ up to time $m$ is $O((d+1)(m+1)^{-1/2})$. Indeed first run from zero for $M=4(d+1)^2$ steps, staying nonnegative and reaching height at least $d$. This event has probability $\gg1/(d+1)$ by summing (5) for heights $d+1$ through $2d+2$ and using Stirling within a bounded number of standard deviations. Multiply by the survival probability from $d$ for $m$ steps and compare to survival from zero for $m+M$ steps.

The reversed-sign walk with increments $W_i-1$ survives from zero for $m$ steps with probability $O((m+1)^{-1/2})$ as well. The probability that its first hit on $-1$ occurs at $r$ is $r^{-1}\Pr(\operatorname{Pois}(r)=r-1)$: reverse and negate the steps to obtain a strictly positive path of total one, and use the same cyclic count. The hit occurs almost surely. In fact stop at $-1$ or at height at least $L$; the expected stopping time is finite, since $L+1$ successive zero counts suffice to force an exit. The mean exit height is zero by Wald's identity, so exit at the top has probability at most $1/(L+1)$. Now sum the first-hit probabilities over $r>m$, using Stirling.

Write $Q_r(d)$ for the probability of a nonnegative path from $d$ to zero of length $r$ for the original increments $1-W_i$. Then
$$
Q_r(d)\ll(d+1)(r+1)^{-3/2}. \tag{6}
$$
For $r\ge3$ split into three nearly equal parts. The first must survive from $d$, the reversed and negated last part must survive from zero, and given these two pieces the middle must have a specified total (probability $O(r^{-1/2})$). Small $r$ are immediate.

The bridge gives height $d$ at time $s$ with conditional probability $P_s(d)Q_{n-s}(d)/P_n(0)$. By (5)–(6) this is
$$
\ll (d+1)^2\frac{(n+1)^{3/2}}{(s+1)^{3/2}(n-s+1)^{3/2}}.
$$
Multiplying by $2^{-d}$ and summing over $d,s$ gives a bounded conditional expectation for the first sum in (4): split $s$ at $n/2$. For $s\ge n/2$ the cruder bound $Q_{n-s}(d)\le\Pr(\operatorname{Pois}(n-s)=n-s+d)$ gives conditional mean $D_s\ll n-s+1$ by the second centered moment, since $P_s(d)/P_n(0)\ll d+1$. For $s<n/2$ use $D_s\le s$. As $W_t\le 1+D_{t-1}$, the second sum in (4) also has bounded conditional expectation. Markov's inequality now gives (4) on at least half the bridges for a fixed absolute $C$, proving the claim.

## 3. Overlapping count windows

Assume (2) diverges. We can omit all $h_j<\sqrt{x_j}$ at a summable cost $O(\sum_j x_j^{-\delta/2})$. Select a residue class of indices with divergent sum modulo a fixed integer $D$ with $c^D\ge16$, and renumber so $x_{j+1}\ge16x_j$. If $u_j$ stays bounded below by a positive constant on an infinite subsequence, the prime marks with $x_j<\log p\le x_j+h_j$ give independent successes with probability bounded away from zero by (3), and we are done. Hence assume $u_j\to0$.

Fix $\eta=1/(8C)$, with $C$ from (4). Define the integer endpoints
$$
L_j=\left\lceil\frac{\log h_j}{b}\right\rceil,\qquad
R_j=\left\lfloor\frac{\log(\eta x_j)}b\right\rfloor,\qquad
n_j=R_j-L_j.
$$
We have $L_j\to\infty$, $n_j=b^{-1}\log(1/u_j)+O(1)\to\infty$ and $R_j-R_i\ge4(j-i)$ for $j>i$. In the i.i.d. Poisson model of mean $b$, let $B_j$ be (4) for the shell counts from $L_j$ to $R_j-1$, in that order. Then $\Pr(B_j)\asymp p_j$.

For $i<j$, disjoint windows give independent events. If $L_i\le L_j<R_i$, the prefix constraint of $B_j$ says the shared segment contains at most $R_i-L_j$ counts. Therefore on $B_j$ the fresh segment $[R_i,R_j)$ must contain at least $R_j-R_i$ counts. If instead $L_j<L_i$, window $j$ contains window $i$. On $B_i\cap B_j$ the difference of the windows contains exactly $n_j-n_i$ counts in that many shells, with $n_j-n_i\ge R_j-R_i$. In both overlapping cases the required count on fresh shells is independent of $B_i$, so
$$
\Pr(B_i\cap B_j)\le \Pr(B_i)\,2^{-\delta(R_j-R_i)}
$$
by the Chernoff estimate $\Pr(\operatorname{Pois}(bm)\ge m)\le e^{m(1-b+\log b)}$. Thus the variance of the number of successes in any finite interval of indices is $O(\sum_j \Pr(B_j))$ over the same interval. Starting past any fixed index, Chebyshev's inequality gives a later success almost surely. Consequently $B_j$ occurs infinitely often, also for the actual shell counts by the eventual coupling and $L_j\to\infty$.

## 4. Uniform conditional estimate for the low labels

Fix a successful window, and abbreviate $n=n_j$, $x=x_j$, $h=h_j$, $L=L_j$, $R=R_j$. Condition on **all** actual shell counts. Label the $n$ points in the window in order of shell and in sampling order within each shell, not by size within a shell. Write $v_i$ for the log of the prime label of point $i$, and $s_i$ for the lower log endpoint of its shell. Then
$$
\sum_i v_i\le 2^R\sum_{t=1}^n W_t2^{t-n}\le x/8,\qquad
\sum_{i=1}^n\frac{2^{i-1}}{s_i}
\le\sum_{t=1}^n \frac{2^{t-D_t}}{2^{L+t-1}}
\le \frac{2C}{h}. \tag{7}
$$
Here $W_t$ denotes the count in local shell $t$, so $t-D_t$ is its final cumulative count. Also $2^n h\asymp_\eta x$. Given all other labels, $v_i$ has probability $O(h/s_i)$ to belong to any specified interval of length $2h$: intersect with its shell and apply (3), noting $h\ge\sqrt x$, $s_i\ge h$, and the shell mass is bounded below.

For each subset $S\subseteq\{1,\ldots,n\}$ put $v_S=\sum_{i\in S}v_i$ and define
$$
F(z)=\sum_S 1_{(x,x+h]-v_S}(z).
$$
For distinct $S,T$, take $i$ the largest index where their indicators differ. Given the other labels, overlap of their intervals requires $v_i$ in an interval of length $2h$. Thus the expected overlap is $O(h^2/s_i)$. For fixed $S$ there are exactly $2^{i-1}$ such $T$ at this index. Including the diagonal and using (7) gives
$$
\int F=2^n h,\qquad \mathbb E\left[\int F^2\,\middle|\, (Z_k)_k\right]\ll_C 2^n h.
$$
By Markov and Cauchy–Schwarz the union of the intervals has length at least $\rho x$ with conditional probability at least $1/2$ for a fixed $\rho>0$, uniform over all successful windows and all conditioning counts.

## 5. Completing the product

For almost every outcome of the counts, infinitely many windows satisfy (4). Therefore, conditionally, with probability at least $1/2$ infinitely many of the above unions have length at least $\rho x_j$: every tail union of these events has probability at least $1/2$. No independence of the conditional label events across windows is needed. Since $L_j\to\infty$ and only finitely many prime counts exceed one almost surely, these subsets eventually give genuine squarefree products of marked primes.

In the unconditioned model define $U_j$ to be the union of
$$
(x_j,x_j+h_j]-\log d
$$
over all squarefree products $d$ of marked primes in the window with $\log d\le x_j/4$; allow $d=1$. By the preceding step and (7), $|U_j|\ge\rho x_j$ infinitely often with positive probability. The set $U_j$ is known in the filtration $\mathcal F_j$ revealing the prime variables with $\log p\le x_j/2$, and lies in $(x_j/2,2x_j]$. Each component has length at least $h_j\ge\sqrt{x_j}$. By (3) the sum of the $\lambda_p$ for $\log p$ in any such component is at least a fixed constant times its length divided by $x_j$; the $O(1/x_j)$ error is absorbed separately for each component.

Let $E_j$ be the event of a marked prime with $\log p\in U_j$. The prime variables here are fresh, so $q_j=\Pr(E_j\mid\mathcal F_j)$ is bounded below by a fixed positive constant when $|U_j|\ge\rho x_j$. Also $E_j\in\mathcal F_{j+1}$. Hence almost surely on $\sum_j q_j=\infty$ infinitely many $E_j$ occur: for any fixed starting index $r$,
$$
\mathbb E\left[\prod_{j=r}^m e^{q_j}1_{E_j^c}\right]\le1
$$
by successive conditioning, and Fatou excludes divergence with no hit after $r$. We obtain infinitely many $E_j$ with positive probability, hence with probability one by the tail zero-one law, since the smallest primes used tend to infinity.

Each hit gives an available squarefree $pd\in A_j$ because the prime is distinct from all factors used for $d$. By Section 1 this proves density one for the multiples of the squarefree members and completes the proof.
