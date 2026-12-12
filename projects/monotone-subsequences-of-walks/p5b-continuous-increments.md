# The continuous case has a different logarithmic power

Let $L_n$ be the longest increasing subsequence length of a walk with iid increments of mean zero and finite positive variance, having a density $g$ with
$$
 \sum_{j\in\mathbb Z}\operatorname*{ess\,sup}_{[j,j+1]}g<\infty .
$$
We propose
$$
 \mathbb E L_n\le \sqrt n\,(\log n)^{3/4}(\log\log n)^{O(1)} .        \tag{1}
$$
This includes the centered Gaussian, uniform and Laplace laws studied by [Mendonça, equation (10) of v2](https://arxiv.org/abs/1610.02709) and discussed in [Mendonça, Schawe and Hartmann, equation (6)](https://arxiv.org/abs/1907.00486). In particular $L_n/(\sqrt n\log n)\to0$ in mean and probability, contradicting the proposed asymptotic. The [continuous lower construction](supporting/walks/continuous.md) gives the matching logarithmic exponent in those three examples. The simple symmetric walk instead has exponent $3/2$ for the logarithmic correction under weak order. The latter observation alone would not test a conjecture about continuous increments.

## Proof of (1)

Use the notation and scaling of the [clock proof](supporting/walks/clock.md). The density condition survives any fixed nonzero rescaling. For a fine bin $B$ of length $1/M$ in $[z,z+1)$, $z\in\mathbb Z$, one has
$$
 \mathbf P_t(S_{t+1}\in B)\le \frac C M \sum_{j\in\mathbb Z}a_j K(S_t-z-j),
 \qquad a_j=\operatorname*{ess\,sup}_{[-j-2,-j+2]}g .
$$
Indeed use $j=\lfloor S_t-z\rfloor$ and the strict lower bound on $K$ on $[0,1]$. Thus for any predictable nondecreasing fine-bin schedule with integer parts spanning less than $H$, the sum of conditional hit probabilities in $n$ trials is bounded pathwise by $CF_H/M$ since every common shift remains admissible and $\sum_j a_j<\infty$.

For a fixed starting integer and $H$ a power of two, list the $HM$ fine bins in order. Any prescribed numbers of hits in the bins define a predictable schedule. At each step aim for the first unfinished bin, advancing upon completing its prescribed count. Stop after all counts are fulfilled or at time $n$. If a subsequence realizing these bin counts exists, the greedy schedule completes them by induction on the hits. We use times $1,\ldots,n$ for the observations, which has the same subsequence law as $0,\ldots,n-1$ by translation.

For the schedule let $Z$ be the hit count and $P$ the sum of conditional hit probabilities, padding with zero after stopping. Then $\mathbb E\exp(Z-(e-1)P)\le1$ by conditioning at each step. Fix a sufficiently large integer $A$. For target total $AHM$ the number of schedules is at most $(e(A+1))^{HM}$ by stars and bars. The probability of any completion with $P\le AHM/(2(e-1))$ is at most
$$
 \exp\big(HM(1+\log(A+1)-A/2)\big).
$$
Take a union bound over polynomially many relevant starting integers and dyadic $H\ge\sqrt n$ in the range of the clock proof.

That proof gives $F_H\le C H(\log n)^{3/2}(\log\log n)^b$ for some fixed $b$ with probability $1-O(n^{-3})$ at the chosen width $H$, which includes the position at time $n$ in the range test. Take $M=\lceil(\log n)^{3/4}(\log\log n)^{b/2+1}\rceil$. Then $CF_H/M$ is below the preceding budget for large $n$. The integer parts of the whole path fit in a width $H$ interval with admissible starting point. Any increasing subsequence of length at least $AHM$ would realize one of the tested schedules via its initial $AHM$ observations. We conclude $L_n<AHM$ there. Using $\mathbb E H\ll\sqrt n$ and the bound $n$ on the exceptional event proves (1).
