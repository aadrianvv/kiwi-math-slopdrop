# A packing criterion for regular short blocks of divisors

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

This companion to [the endpoint in Tenenbaum’s block Behrend criterion](PROOF.md) treats both sides of the transition, including the upper-class correction beyond the law of the iterated logarithm. It is still a result about blocks, not a characterization of all Behrend sequences.

All logarithms are natural. Let $b=\log 2$, $A=\bigcup_i (T_i,T_i H_i]\cap\mathbb Z_{>1}$, $x_i=\log T_i\to\infty$, $g_i=x_{i+1}-x_i$ and $h_i=\log H_i$. Assume eventually
$$
0<h_i\le g_i,\qquad x_{i+1}<2x_i,\qquad
(h_j,g_j)\asymp(h_i,g_i)\quad(x_i\le x_j\le2x_i), \tag{1}
$$
with uniform componentwise comparability. In this note we additionally suppose
$$
\log^+ h_i=O((\log x_i)^\theta),\qquad 0<\theta<1/2. \tag{2}
$$
In particular this includes all bounded $H_i$. We will use the classical [Davenport–Erdős theorem as stated in Hall and Tenenbaum, *On Behrend sequences* (1992), equation (1.3)](https://tenenb.perso.math.cnrs.fr/PPP/Behrend.pdf#page=1). See also their Theorem 2 for the constant-factor blocks starting at $\exp(i^\lambda)$, and [Tenenbaum (1996), Theorem 1 and Corollary 2](https://tenenb.perso.math.cnrs.fr/PPP/BlockBehrend.pdf#page=3), for the block framework and geometric example.

## Statement

For large integers $n$, write
$$
J_n=\{i:e^n\le x_i<e^{n+1}\},\quad
h(n)=\tfrac13\min_{i\in J_n}h_i,\quad g(n)=\min_{i\in J_n}g_i,\quad
a_n=b^{-1}\log\frac{g(n)}{h(n)},\qquad z_n=\max\{1,(a_n-n)/\sqrt n\}.
$$
For each dyadic time block $2^m\le n<2^{m+1}$ independently do the following:

* Discard indices with $z_n>n^{1/12}$.
* From the remaining indices retain one $n$ minimizing $z_n$ (break ties by smallest index) and remove it and all indices $j$ with $|\log j-\log n|\le z_n^{-2}$. Repeat until none remain. Denote the retained indices by $I_m$.

**Theorem.** Under (1)–(2), $A$ is Behrend if and only if
$$
\boxed{\displaystyle \sum_m\sum_{n\in I_m}\frac{\exp(-z_n^2/2)}{z_n}=\infty.} \tag{3}
$$
In the divergent case the squarefree members alone suffice; in the convergent case even allowing all members, the lower density of the multiples is less than one.

**Geometric example.** Suppose $T_{i+1}/T_i$ stays between two fixed constants greater than one and for large $i$
$$
H_i=1+i^{-b}\exp\!\left(-C\sqrt{\log i\ \log\log\log i}\right).
$$
Then $A$ is Behrend exactly for $C\le\sqrt2\,b$. More finely, with the same spacing, for
$$
H_i=1+i^{-b}\exp\!\left(-b\sqrt{\log i\left(2\log\log\log i+
c\log\log\log\log i\right)}\right)
$$
the answer is yes exactly for $c\le3$. These formulae prescribe only the tail where the roots are real. The equality decisions do not follow from the ordinary law of the iterated logarithm.

## 1. A boundary test for Poisson counts

Let $S_n$ be the sum of $n$ independent Poisson variables of mean one, using one common sequence throughout. For any deterministic real boundary $a_n$, define $z_n,I_m$ as above. Then
$$
\Pr(S_n\ge a_n\ \text{infinitely often})=
\begin{cases}
1&\text{if (3) diverges},\\
0&\text{if (3) converges}.
\end{cases} \tag{4}
$$
Moreover the same zero or one holds for $a_n\pm n^\alpha$ for each $0<\alpha<1/2$.

We supply the details of this upper-class test so that nonmonotone boundaries and equality are both covered. Write $Y_n=(S_n-n)/\sqrt n$, $p(z)=e^{-z^2/2}/z$ for $z\ge1$. Uniformly for $1\le z\le 3n^{1/12}$,
$$
\Pr(Y_n\ge z)\asymp p(z). \tag{5}
$$
Indeed Stirling at $k=\lceil n+z\sqrt n\rceil$ gives mass comparable to $n^{-1/2}e^{-z^2/2}$, the logarithmic Taylor error being $O((1+z^3)/\sqrt n)$. Successive mass ratios $n/(k+i)$, $i\ge1$, bound the tail by $O(\sqrt n/z)$ times that mass; their first $\lfloor\sqrt n/z\rfloor$ successive products are bounded below by a fixed constant by summing $(k+i-n)/n$. Indices with $z_n>n^{1/12}$ have summable crossing probabilities by (5). If $a_n<n+\sqrt n$ infinitely often then (3) diverges, since each dyadic block meeting that subsequence retains a point with $z_n=1$. Thus for convergence it suffices to consider the unclipped thresholds eventually, and for divergence proving crossings at $z_n$ suffices.

In one dyadic block let $P_m$ be the probability that $Y_n\ge z_n$ for at least one nondiscarded $n$. We claim
$$
P_m\asymp \sum_{n\in I_m}p(z_n). \tag{6}
$$
For the upper bound take a retained index with $z=z_n$. All the indices it removes have thresholds at least $z$, and their maximum $N$ and minimum $M$ satisfy $N/M\le\exp(2/z^2)$. Stop at the first crossing of level $z$ among these indices, including the retained one. If it occurs at $j$, the future centered increment up to $N$ has variance $N-j\le 2N/z^2$ and conditional mean zero. With conditional probability at least $1/2$, it is at least $-2\sqrt N/z$. Thus $Y_N\ge z\sqrt{j/N}-2/z\ge z-3/z$ with at least that probability. By (5) this costs $O(p(z))$, using the trivial bound for $1\le z\le3$.

For the lower bound let $n<j$ be retained, $u=z_n$, $v=z_j$, $w=\min(u,v)$ and $\Delta=\log(j/n)$. For $A_n=\{Y_n\ge z_n\}$ we have
$$
\Pr(A_n\cap A_j)\ll p(w)\exp(-c_0 w^2\Delta). \tag{7}
$$
To verify this, let $r=\sqrt{n/j}$, so $1-r\asymp\Delta$ in a dyadic block. Either $Y_n\ge w(1+(1-r)/2)$, which has the stated bound by (5), or the independent increment $S_j-S_n$ exceeds its mean by at least $w\sqrt j(1-r)/2$. Its Poisson Chernoff bound is $\exp(-c_1 w^2(1-r))$, since $j-n=j(1-r^2)$ and $w\le j^{1/12}$. Multiply by $\Pr(Y_n\ge w)$ in this latter case.

There is also the bound $O(p(\max(u,v)))$. Taking a weighted geometric mean of this bound (weight $3/4$) and (7) (weight $1/4$), we obtain
$$
\Pr(A_n\cap A_j)\ll
\sqrt{p(u)p(v)}
\exp\{-c_2(w^2\Delta+|u^2-v^2|)\}. \tag{8}
$$
The exponential kernel has bounded row sums. Indeed, retained points have separation in log time greater than $1/\min(u,v)^2$. For $v\in[u/2,2u]$, spacing is at least $1/(4u^2)$ and the first exponential gives a geometric sum. For $v<u/2$ there are $O(1+u^2)$ such points with an exponentially small factor in $u^2$. For $v>2u$ split into dyadic size classes $V\le v<2V$, each with $O(1+V^2)$ points and an exponentially small factor in $V^2$. Thus (8) and $2\sqrt{ab}\le a+b$ bound the second moment of the retained crossing count by $O(\sum_{I_m}p(z_n))$. Its mean is comparable to that sum by (5). Cauchy–Schwarz proves (6).

For two dyadic block events $D_m,D_l$ counted by $P_m,P_l$ with $l>m$, we have
$$
|\operatorname{Cov}(1_{D_m},1_{D_l})|
\le 2^{(m+1-l)/2}\sqrt{P_mP_l}. \tag{9}
$$
Here are details of the dependence bound. Put $s=2^{m+1}-1,t=2^l$. By independent increments, the covariance equals that of the two conditional expectations given $S_s$ and $S_t$, respectively: first integrate the future after $t$, then the past before $s$ given its final count. For the count variables the maximal correlation is at most $\sqrt{s/t}$. Indeed the coefficients of $G_s(z)=e^{-sz}(1+z)^{S_s}$ are orthogonal in $L^2$, since
$$
\mathbb E G_s(z)G_t(w)=e^{szw}\quad(s\le t).
$$
The degree-$k$ coefficient has squared norm $s^k/k!$; the correlation between normalized coefficients of equal degree is $(s/t)^{k/2}$ and different degrees are orthogonal. The coefficients are complete: orthogonality of a function $F(S_s)$ to all coefficients makes $\mathbb E[F(S_s)(1+z)^{S_s}]$ identically zero, by analyticity (Cauchy–Schwarz and the Poisson exponential moments). Expanding at $z=-1$ gives $F=0$ on the support. The centered functions have no degree-zero term, proving (9).

If $\sum P_m$ diverges, (9) and the summable geometric kernel give variance $O(\sum P_m)$ for every finite sum of the indicators. Starting past any fixed block, Chebyshev’s inequality shows that almost surely there is a later success. If $\sum P_m$ converges use the first Borel–Cantelli lemma. This proves (4).

For robustness, take $\alpha<\gamma<1/2$. Add independent Poisson increments of means $d_i=i^\gamma-(i-1)^\gamma$ to the original ones; the cumulative addition is at least $n^\alpha$ eventually almost surely by the Poisson lower-tail bound. The law of the resulting sequence of increments is absolutely continuous with respect to the original law. In fact the finite likelihood ratios
$$
\prod_{i\le n} e^{-d_i}(1+d_i)^{S_i-S_{i-1}}
$$
are a martingale with second moments $\exp(\sum_{i\le n}d_i^2)$ uniformly bounded; their $L^2$ limit is a density by checking cylinder events. If (4) gives probability one, the enlarged process crosses $a_n+n^\alpha$ infinitely often almost surely under this coupling. To transfer this assertion back we use equivalence: the reverse finite likelihood ratios have second moments $\exp(\sum_{i\le n}d_i^2/(1+d_i))$ under the enlarged law, also bounded. If (4) gives zero, infinitely many crossings of $a_n-n^\alpha$ by the original process would force infinitely many crossings of $a_n$ by the enlarged one, an event of probability zero. This proves the robustness assertion.

## 2. Passage to prime coordinates

Write $X=e^n$, $h=h(n)$, $g=g(n)$. The comparability argument in Section 1 of the endpoint result works unchanged on $[X,eX)$: at most a fixed number of comparison steps are needed to cover a factor $e$ because each two steps can advance by more than a factor two. In particular
$$
|J_n|\asymp X/g,\quad g\le eX,\quad
h_i\asymp h,\quad g_i\asymp g\ (i\in J_n),\quad h\ge X^{-C}. \tag{10}
$$
Use the Poisson prime coordinates $N_p$ of means $\lambda_p=-\log(1-1/p)$ as in the endpoint proof. For integer $l\ge0$ let $Z_l$ count points in $e^l<\log p\le e^{l+1}$. These are independent Poisson variables of means $1+O(e^{-l})$, by the prime number estimate of Section 2 there. Write $K_n=\sum_{0\le l<n}Z_l$. We can couple these counts to independent mean-one Poisson increments with only finitely many discrepancies almost surely: in each coordinate use a common Poisson part of the smaller mean and an independent excess of the difference, whose means are summable. Thus $K_n=S_n+O(1)$ almost surely. Also $K_n\sim n$ and $Z_n=O(\log n)$ almost surely, by the strong law and exponential tails.

Choose $\theta<\alpha<\gamma<1/2$. The robustness in Section 1 at exponent $\gamma$ shows:

* If (3) diverges, $K_n\ge a_n+n^\alpha$ infinitely often almost surely.
* If (3) converges, $K_{n+2}<a_n-n^\alpha$ eventually almost surely.

## 3. Divergence gives squarefree hits

For large $n$ define the deterministic shell cutoffs
$$
l_0=\lceil\log\max(1,h)+A_0\log n\rceil,\qquad
l_1=n-\lceil 3\log n\rceil
$$
where $A_0$ is a sufficiently large fixed constant. Use shells $l_0\le l<l_1$, with $k=\sum_{l_0\le l<l_1}Z_l$. By (2) and the almost sure estimates just obtained, $K_n-k=O(n^\theta+\log^2 n)=o(n^\alpha)$ almost surely. Also the sum of log primes used, with Poisson multiplicities, is at most $e^{l_1}K_n\le X/4$ eventually.

Fix $1<a<1/b$. Almost surely for all large $n$,
$$
\sum_{l_0\le l\le i}Z_l\le a(i+1-l_0)+D\log n\qquad(l_0\le i<l_1) \tag{11}
$$
for a sufficiently large fixed $D$. Indeed the prefix means are $i+1-l_0+O(1)$ uniformly, so the exponential Markov estimate in the endpoint proof, summed over the lengths, gives failure probability $O(n^{-sD})$ for $s>0$ with $e^s-1<as$. First fix $D$ with $sD>2$, and then take $A_0>Db+5$. In the notation of Section 3 of the endpoint proof, labeling in shell order, (11) gives
$$
\sum_{i=1}^k 2^{i-1}/s_i\ll n^{Db} e^{-l_0}\ll 1/h
$$
where $s_i$ denotes the lower log endpoint of the shell of label $i$. This follows by summing a geometric series of ratio $2^a/e$. The estimates are uniform also at the exceptional high-count times.

Condition now on **all shell counts**. For almost every such outcome, infinitely many $n$ meet the above bounds and $k\ge a_n$. At these times apply the conditional collision argument of the endpoint proof, Section 4, to the union $B=\bigcup_{i\in J_n}(x_i+h,x_i+2h]$. Its only inputs are (10), the last sum bound, and the conditional single-label estimate $O(h/s_i)$, valid since $s_i\ge n^5$ and $h\ge X^{-C}$. Explicitly, the integral of the multiplicity of all translates by negatives of subset sums of log labels is $2^k|B|$ and its squared integral in the sense of the integral of the square has conditional expectation $O(2^k |B|(1+2^kh/g))$. Thus with conditional probability at least $1/2$ their union has length $\gg X$ because $2^kh/g\ge1$. The constants do not depend on which qualifying counts occurred.

The probability of infinitely many such large unions, conditional on those counts, is at least $1/2$ by the limsup inequality for probabilities; independence between different times is not claimed. Almost surely only finitely many primes have $N_p\ge2$, since $\sum_p\lambda_p^2<\infty$. As $l_0\to\infty$ the log subsets used are therefore genuine squarefree product logarithms eventually.

It follows that with positive probability, for infinitely many $n$, the union of $B$ shifted by negatives of logs of squarefree marked products of log size at most $X/4$ from the designated shells has length $\gg X$. On at least one fixed residue class of $n$ modulo $4$ this occurs infinitely often with positive probability. This event at each $n$ uses only low labels. Returning to the unconditioned law, reveal the low primes up to log size $X/2$, and use a fresh prime with log in $[X/2,6X]$. Each component of the union has length at least $h$; the prime intensity in it is bounded below by a fixed constant times its length divided by $X$, by the same prime number theorem estimate (split the fixed-ratio range if needed). Thus the conditional success probability is bounded below by a fixed positive constant on these low-label events. The next reveal includes all this range. The conditional Borel–Cantelli and tail zero-one argument from Section 5 of the endpoint proof gives infinitely many hits almost surely and hence density one, using only squarefree divisors.

## 4. Convergence rules out density one even with prime powers

Extend the independent marks to independent geometric exponents $V_p$ of tail probabilities $\Pr(V_p\ge k)=p^{-k}$ for integers $k\ge0$, coupled so that $V_p>0$ exactly when $N_p>0$. This can be done independently at each prime by sampling the remaining exponent conditional on a mark. Almost surely only finitely many primes have $V_p\ge2$. Therefore almost surely each divisor allowed by the $V_p$ has the form
$$
c\prod_{i\in S}p_i
$$
where $p_i$ are distinct marked primes with $\log p_i>1$, and $c$ belongs to a random **finite** set of integers, accounting for extra prime powers and the primes with $\log p\le1$. For example, take all divisors of the finite product of $p^{V_p}$ over these exceptional primes.

For each fixed positive integer $c$ consider the possibility of
$$
\log c+\sum_{i\in S}v_i\in B^*:=\bigcup_{i\in J_n}(x_i,x_i+h_i], \tag{12}
$$
where we allow *any* subset of labels through shell $n+1$, including repeats. These shells suffice since $x_i+h_i\le 2eX<e^{n+2}$. Again condition on all shell counts. Almost surely eventually $K_{n+2}\le 2n$ and $K_{n+2}<a_n-n^\alpha$. For (12) to hold some label must have log value at least $X/(4n)$ for all sufficiently large $n$ depending on $c$. For each nonempty subset, choose a label of largest shell before revealing its value. If its shell lower endpoint $t$ is less than $X/(4en)$ the event is impossible. Otherwise, conditional on the other labels, the probability of (12) is
$$
\ll h(1/g+1/t)\ll n h/g .
$$
This is the single-shell interval bound, now for $B^*$ with widths $O(h)$ and starts $g$-separated; the estimate is uniform in the offset, and $t\ge X/(4en)$ is more than sufficient. A union bound over the $2^{K_{n+2}}$ subsets gives probability
$$
\ll n(h/g)\,2^{K_{n+2}} \ll n\,2^{-n^\alpha}
$$
eventually, a summable bound. Thus for every fixed $c$ only finitely many scales are hit almost surely; intersect over all $c$ before applying this to the random finite exceptional set. All permissible divisors together consequently hit only finitely many scales almost surely.

There is some deterministic starting scale past which no hit occurs with positive probability. The earlier blocks form a finite set of integers exceeding one. Forcing every prime in them to have exponent zero is an event of positive probability and cannot decrease the no-tail-hit probability: this follows by coupling with the original independent exponent vector and setting the specified coordinates to zero. Hence there is positive probability of **no** hit in the whole sequence. By CRT and continuity from below, the hit probability equals the limit of the densities of the multiples of finite prefixes, which is the lower density of $M(A)$ by Davenport–Erdős. This proves necessity.

## 5. The two boundaries in the example

For the geometric spacings $x_i\asymp i$, so $\log i=n+O(1)$ on $J_n$ and $g(n)\asymp1$. In the first example with $C>0$ we get
$$
z_n^2=(C/b)^2\log\log n+o(1).
$$
For $C\le0$ the clipped values are eventually $1$. In the second example
$$
z_n^2=2\log\log n+c\log\log\log n+o(1).
$$
Both examples satisfy (1)–(2) by direct comparison over bounded ratios of the indices.

For $2^m\le n<2^{m+1}$ in the nonconstant cases, the squared levels vary by $O(1)$ and equal $Z_m^2+O(1)$ where $Z_m^2=(C/b)^2\log m$ or $Z_m^2=2\log m+c\log\log m$, respectively. No indices are discarded for large $m$. Spacing and coverage by the greedy construction give $\asymp Z_m^2$ retained indices: an interval of bounded log-time length has that packing order, and the grid mesh is $O(2^{-m})=o(Z_m^{-2})$. The series in (3) therefore has terms per block comparable to $Z_m\exp(-Z_m^2/2)$. This gives the first stated threshold with equality included; in the second case it gives $\sum_m m^{-1}(\log m)^{(1-c)/2}$, divergent exactly at $c\le3$.
