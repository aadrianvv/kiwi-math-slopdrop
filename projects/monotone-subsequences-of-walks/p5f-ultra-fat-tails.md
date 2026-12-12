# The polynomial exponent of the ultra-fat-tailed walk

[Robin Pemantle and Yuval Peres, §7](https://arxiv.org/pdf/1602.02207#page=11) ask for existence of $\lim\log L(n)/\log n$ for their ultra-fat-tailed walk. We prove that it exists almost surely and strengthen their numerical bounds. We obtain, for a deterministic $\beta$,
$$
 \mathbf E L(n)\asymp n^\beta,\qquad
 \frac57<\beta\le\sqrt{73/24}-1<0.745.
$$
A separate [interval computation](supporting/ultra/profile.md) narrows this to $0.7155\le\beta\le0.7160$. See the [sources and priority notes](supporting/ultra/ultra-prior.md). The lower endpoint uses a short [integer certificate](supporting/ultra/certificate.py). The fair-sign exponent is also computable by finite recursions with certified error tending to zero. The [limit argument](p5g-separable-permutations.md) gives convergence in distribution and in all positive moments, hence also existence of a positive leading constant. The [fair-sign supplement](supporting/ultra/fair.md) gives almost sure convergence in two specific permutation couplings.

The walk in question takes values in a non-Archimedean ordered group. The result also concerns the longest increasing subsequence in the model of random recursive separable permutations of [Féray and Rivera-Lopez](https://arxiv.org/abs/2306.04278). The first part works for every fixed sign bias $0<p<1$ in the latter model. [Adhikari, Borga, Budzinski, Da Silva and Sénizergues](https://arxiv.org/pdf/2506.19123#page=8) treat the distinct Brownian separable model. Their §1.3, p.8, explicitly suggests investigating the recursive version. Their §4 uses a related supermultiplicativity strategy for uniform binary trees. Here the two-sided estimate comes from the exchangeability of the spacings of the largest steps and consistency of uniform restriction.

## 1. Comparisons, sampling, and tails

Among $n$ ordered positions put independent uniform priorities on the $n-1$ intervening edges, and independent signs, positive with probability $p$. Position $j>i$ exceeds position $i$ exactly when the highest-priority edge between them has positive sign. For $p=1/2$ this is exactly the relative order of the ultra-fat-tailed partial sums starting with $S_1$. The root split at the largest edge is uniform in $1,\ldots,n-1$. Given the split, both pieces are independent copies, joined by direct sum for a positive edge and skew sum otherwise. This is [Pemantle–Peres, Proposition 4.1](https://arxiv.org/pdf/1602.02207) at the level of comparisons. It identifies the same law as the recursive separable permutations by [Féray–Rivera-Lopez, Proposition 4.2](https://arxiv.org/pdf/2306.04278). A uniformly random subset of $k$ positions, independently chosen, induces this same law at size $k$ by their Proposition 3.10. In particular these results transfer to samples from the random recursive separable permuton by their Proposition 1.7.

Write $L_n$ for the longest increasing subsequence length, $a_n=\mathbf E L_n$, and $a_0=0$. The biased analogue of the recursion gives
$$
 a_n\ge \frac{1+p}{n-1}\sum_{j=1}^{n-1}a_j,
 \qquad a_n\ge\prod_{j=1}^{n-1}(1+p/j)\ge n^p.                 \tag{1}
$$
Indeed in the negative case take the mean of the two scores as a lower bound for their maximum. Equality in the first recurrence with initial value one gives the product, and $1+p/j\ge (1+1/j)^p$.

For a fixed horizon, or an independent positive geometric horizon, the score $X$ satisfies
$$
 \Pr(X\ge i+j)\le\Pr(X\ge i)\Pr(X\ge j)\qquad(i,j\ge1).        \tag{2}
$$
Stop when the prefix first attains length $i$. To reach $i+j$, the remaining positions must themselves have score at least $j$. Their internal edges are fresh and the remaining horizon is bounded in law by the original, by memorylessness in the geometric case. This is the new-better-than-used (NBU) property of [Pemantle–Peres, Proposition 3.3](https://arxiv.org/pdf/1602.02207) extended to geometric horizons. In particular for $\mu=\mathbf EX$,
$$
 \Pr(X\ge k)\le 2^{-\lfloor k/\lceil2\mu\rceil\rfloor},\qquad
 \Pr(X< k)\le k/\mu,                                             \tag{3}
$$
by Markov and iteration, or for the second inequality by summing tails in groups of $k$.

## 2. Two-sided multiplicative estimate

For $m,n\ge1$ we have
$$
 \tfrac14 a_m a_n\le a_{mn}\le C_p a_m a_n,
 \qquad C_p=56/(1-2^{-p}).                                       \tag{4}
$$
Assume $m,n\ge2$. Cut the $mn$ positions at the $m-1$ highest-priority edges. Their locations are a uniform subset and the block sizes $B_1,\ldots,B_m$ are a uniform positive composition of $mn$. Comparisons across blocks form a size-$m$ copy of the model, independent of the sizes and within-block scores $X_i$. Indeed a uniform ordering of all the edges has independent relative orders within the chosen set and each remaining interval once the chosen locations are fixed. The same independence holds for their signs.

Select an optimal subsequence of the block order without using sizes or scores, and concatenate optimal subsequences of its blocks. Each selected block has $\Pr(B_i\ge\lceil n/2\rceil)\ge1/2$ by a union bound on early cuts for the first block and exchangeability. Also $a_n\le2a_{\lceil n/2\rceil}$ by splitting at the middle. This proves the lower estimate.

For the converse, a subsequence uses an increasing subset of the blocks. Its size is at most the sum, over integers $j\ge1$, of the optimal scores of the block order restricted to $\{i:X_i\ge j\}$. Conditional on its size $K_j$, this set is uniform and independent of the block order. Thus by uniform restriction,
$$
 a_{mn}\le\sum_{j\ge1}\mathbf E a_{K_j}.
$$
For $1\le k\le m$, applying the lower estimate with $k$ and $\lfloor m/k\rfloor$ and using (1) gives $a_k\le 8a_m(k/m)^p$. Jensen therefore gives
$$
 a_{mn}\le 8a_m\sum_{j\ge1}\Pr(X_1\ge j)^p.
$$
The tail of $B_1$ at $b$ is at most $(1-(m-1)/(mn-1))^b$ for the event $B_1>b$, by sampling the first $b$ locations without replacement. Thus $X_1$ is dominated by the score at an independent positive geometric horizon of mean $2n$. The latter has mean at most $3a_n$ by partitioning into blocks of length at most $n$. Formula (3) bounds the sum by $7a_n/(1-2^{-p})$, proving (4).

By monotonicity and the lower estimate, taking powers of fixed $m\ge2$ and interpolating between consecutive powers gives
$$
 \liminf_{n\to\infty}\frac{\log a_n}{\log n}
 \ge\frac{\log(a_m/4)}{\log m}.
$$
Taking $m$ along a limsup sequence proves existence of a deterministic exponent $\beta=\beta(p)$. Applying both estimates in (4) along powers of $m$ now gives
$$
 \frac{\log(a_m/4)}{\log m}\le\beta\le\frac{\log(C_pa_m)}{\log m}.
$$
This proves $a_n\asymp_p n^\beta$ and provides a certified bracket from any finite recursion. By (3) and Borel–Cantelli on dyadic sizes, the exponent holds almost surely in the original walk and any coupling with nondecreasing scores, including the recursive permutation growth and nested permuton samples.

## 3. Upper bound for fair signs

Randomize the size by a rate-one binary Yule process. Each leaf splits into two at rate one independently, with a fair sign at the branch. This gives recursive separable permutations since the next split is at a uniform leaf, as in §1.1 of Féray–Rivera-Lopez. At time $t$ the number of leaves has the positive geometric law with parameter $e^{-t}$, independently of the embedded chain. This follows from the pure birth rates $k$ at size $k$ or by solving the generating function equation $G'=G^2-G$, $G_0(z)=z$. Thus the score $X=X(t)$ satisfies (2) and
$$
 \mu(t)=\mathbf E X\asymp e^{\beta t},
$$
using §2 and the fixed positive probability of at least $e^t$ leaves.

For independent copies $X,Y,Z$ at time $t$ set
$$
 h=\mathbf E\min(X,Y),\qquad q=\mathbf E\min(X,Y,Z).
$$
The evolution of the law of $X$ has derivative equal to the law of a fair mixture of $X+Y$ and $\max(X,Y)$ minus the law of $X$. Indeed condition on the root split time of density $e^{-s}$ and differentiate the resulting convolution. This is justified in first-moment weighted total variation by the geometric size bound locally uniformly in time and continuity of the finite-size probabilities. Consequently
$$
 \mu'=\mu-h/2,\qquad
 h'=\mathbf E\min(X+Y,Z)-q.                                        \tag{5}
$$
For the second identity differentiate in each independent factor, using $\mathbf E\min(\max(X,Y),Z)=2h-q$.

Let $G$ have the geometric law on the **nonnegative** integers of mean $\mu$. Write $f_i=\Pr(X\ge i)$ and $g_i=\Pr(G\ge i)$ for $i\ge1$. By (2), $\sum_{j>i}f_j\le\mu f_i$. Iteration gives $\sum_{j\ge i}f_j\le\sum_{j\ge i}g_j$ since both total sums equal $\mu$ and $g_i=(\mu/(1+\mu))^i$. Thus $X$ is dominated by $G$ in convex order, as in Pemantle–Peres, Proposition 3.4 and Corollary 3.5. The function $\min(x+y,z)$ is separately concave. Replacing all three variables successively by independent copies of $G$ gives
$$
 \mathbf E\min(X+Y,Z)\ge\tfrac34\mu-O(1).
$$
For instance couple each geometric to the floor of an exponential of mean $1/\log(1+1/\mu)\ge\mu$. Flooring costs at most two and the exponential minimum has mean $3/4$ of the exponential mean by integrating $(1+s)e^{-2s}$.

The same tail comparison also gives
$$
 3h-q=\sum_{i\ge1}(3f_i^2-f_i^3)
 \ge\sum_{i\ge1}(3g_i^2-g_i^3)
 =\tfrac76\mu+O(1).
$$
Indeed $3u^2-u^3$ is convex on $[0,1]$. Take the tangent at each $g_i$, whose slopes are nonnegative and decreasing in $i$, and sum by parts using $\sum_{i=1}^k(f_i-g_i)\ge0$. The last estimate is the geometric series. Therefore $r=h/\mu$ obeys
$$
 r'\ge 23/12-4r+r^2/2-O(1/\mu).
$$
The limiting polynomial is strictly decreasing on $[0,1]$ with zero $r_*=4-\sqrt{73/6}$. Since $\mu\to\infty$, the derivative is bounded below by a positive constant whenever $r\le r_*-\epsilon$ at large times. Thus $\liminf r\ge r_*$. Integrating $(\log\mu)'=1-r/2$ proves $\beta\le\sqrt{73/24}-1$.

## 4. A certified lower bound for fair signs

For $b>0$ define $W_0=1$, and recursively form $W_{j+1}$ from two independent copies $X,Y$ of $W_j$ and an independent uniform $U$ on $[0,1]$ by applying, with equal probability, sum or maximum to
$$
 U^b X,\qquad (1-U)^bY.
$$
If $\mathbf E W_J>1$ at any fixed depth $J$, then $\beta>b$. Indeed the strict inequality persists at some $b'>b$ by finite-depth continuity. Expose the top $J$ splits in the finite recursion, stopping early at singletons. Give each resulting block of size $k$ weight $k^{b'}$, and combine by the exposed sums and maxima. After division by $n^{b'}$ the expected result tends to $\mathbf E W_J$ evaluated at $b'$ by coupling the uniform integer splits to the continuous splits, using bounded convergence at fixed depth. Hence the expected result before normalization exceeds $n^{b'}$ for all large $n$. Choose $c>0$ so $a_k\ge ck^{b'}$ for smaller sizes. Induct on $n$, conditioning on the exposed splits and applying Jensen to the convex nondecreasing function of the remaining block scores. The induction hypothesis and homogeneity give $a_n\ge cn^{b'}$.

Here is the finite computation for $b=5/7$. We maintain a uniform distribution on $N=16$ atoms with values stored as integers in units $1/C$, $C=10^7$. At each step this distribution is a lower bound in increasing convex order for $W_j$. This order is preserved when combining independent copies, since for fixed other arguments both sum and maximum are increasing convex in each input. Divide the uniform variable into $N$ equal bins numbered from zero. On bin $i$ replace the multiplier $U^b$ by $u_i/C$, where
$$
 P_i=\left\lfloor C N\tfrac7{12}(i/N)^{12/7}\right\rfloor,
 \qquad u_i=P_{i+1}-P_i-1.
$$
For $(1-U)^b$ use the reflected index. These nonnegative multipliers lie below their conditional means. Joint convexity and monotonicity in the two multipliers for fixed atom scores prove validity by conditional Jensen.

There are now $2N^3$ equiprobable results in units $1/C^2$. Sort, partition into $N$ consecutive equal-sized groups and replace each group by its mean rounded down to units $1/C$. Conditional Jensen proves validity once again. Starting at $C$ in every slot, [the certificate](supporting/ultra/certificate.py) uses only integer arithmetic. After 128 steps the sum of the 16 stored integers is $160009878>160000000=NC$. This proves $\mathbf E W_{128}>1$ and hence the claimed strict bound.
