# Above the central window

Keep the notation of [the central proof](../../p10g-inversions.md). Let $p_N$ denote the probability that a uniform permutation has at least $m$ inversions. Whenever $z=(m-\mu_N)/\sigma_N\to+\infty$ and $m\le\binom N2$,
$$
             \log b_m(N)\sim\log p_N.
$$
In the moderate range $z=o(\sqrt N)$ both logarithms are equivalent to $-z^2/2$. This gives the logarithmic rate only. The [Gaussian equivalent](relative.md) improves this for $z=o((N/\log^3 N)^{1/4})$. There are also equivalents for [complete reversal](../../p10h-reversal.md) and [linear budgets near reversal](linear.md).

Write $P_N$ for the stationary probability that the threshold is attained anywhere in the unit time interval. Certainly $P_N\ge p_N$. By the transfer inequality, once $P_N\to0$, $b_m(N)\asymp P_N$.

## Macroscopic excess

For $m-\mu_N\ge cN^2$, bounded differences applied to independent Gaussian coordinates give $p_N\le e^{-c'N}$ since changing one coordinate alters the count by at most $N$. It suffices to show $P_N\le C N^{12}p_N$. Divide the unit interval into $N^{12}$ cells. In one cell form the graph of pairs having a tie, and let $r$ be the maximum matching size. Then $\Pr(r\ge j)\le(C N^{-4})^j$ by the union bound on $j$ disjoint pairs, each with probability $O(N^{-6})$. Once the $2r$ endpoints of a maximal matching have been removed, all remaining labels stay in fixed order. Hence the number of strict rankings seen in that cell is at most $N^{2r}$ and has bounded expectation by summing the tail. By exchangeability the expected number of these rankings having at least $m$ inversions is at most $C p_N$. A threshold hit can be tested using strict rankings almost surely since single ties are crossed immediately and simultaneous ties are polar. A union bound proves the claim.

## Moderate excess

Write $d=m-\mu_N$, so $d=z\sigma_N$, $z\to\infty$ and $z=o(\sqrt N)$. Use $I-\mu_N=A_N+D_N$ as in the central proof. For fixed $\epsilon>0$ the moment expansion in [the lower-side proof, §1](hard.md) gives
$$
      \Pr(|D_N|>\epsilon d)\le C e^{-c\epsilon d/N}
$$
at each grid point. A union bound costs $O(N^{12})$ and the resulting log probability divided by $z^2$ tends to $-\infty$. The same is true of the probability of any cell with $r\ge\lceil\epsilon d/(4N)\rceil$, using the preceding matching estimate. Otherwise the oscillation of $I$ in each cell is at most $\epsilon d$ for large $N$, since only pairs involving the matching endpoints can contribute. Thus outside these exceptions a threshold hit forces $\sup_{[0,1]} A_N/\sigma_N\ge(1-2\epsilon)z$.

For any fixed $a>0$, at each time $s$,
$$
        \log\Pr(A_N(s)/\sigma_N\ge a z)\sim-a^2z^2/2 .
$$
Indeed $A_N/\sigma_N$ is a sum of independent centered variables bounded by $C/\sqrt N$ with total variance $1+o(1)$. For its log moment generating function $L$, the second derivative is $1+o(1)$ uniformly on $|\lambda|\le C' z$ for any fixed $C'$, by the uniform $1+o(1)$ density ratios of the individual tilts and the variational formula for variance as a minimum squared error. Thus $L(\lambda)=(1+o(1))\lambda^2/2$ and $L'(\lambda)=(1+o(1))\lambda$. Use Chernoff at $az$ for the upper bound. Tilting at $(a+\delta)z$ places the sum in $[az,(a+2\delta)z]$ with probability tending to one by Chebyshev. Undo the tilt and let $\delta\downarrow0$ for the lower bound.

To pass to the supremum observe that $f(X_i(t))-f(X_i(s))$ is symmetric by reversibility. Its exponential moment at $\lambda$ equals its expected hyperbolic cosine, bounded by that of $\lambda\|f'\|_\infty(X_i(t)-X_i(s))$ by Lipschitz continuity. Thus the normalized sum has increment exponential moment at most $e^{C\lambda^2|t-s|}$ for every real $\lambda$. For any $\epsilon>0$ choose a fixed fine dyadic mesh $2^{-j}$. Except with probability at most
$$
 \sum_{r\ge0} C2^{j+r}\exp(-c\epsilon^2 z^2 2^{j+r/2}),
$$
all neighboring increments on level $j+r$ are at most $c_0\epsilon z 2^{-r/4}$, taking $c_0$ small enough to make their geometric sum at most $\epsilon z$. Continuity gives the same approximation error when replacing the supremum by the level-$j$ maximum. Take $j$ so large that the exceptional probability is at most $e^{-z^2}$ eventually. The fixed-time upper estimate with $a=1-3\epsilon$ now bounds $P_N$ up to these negligible errors and a fixed mesh factor. The fixed-time lower estimate with $a=1+\epsilon$ and the degenerate remainder bound give the reverse lower bound for $p_N$. Sending $\epsilon$ to zero proves the assertion. Subsequences cover thresholds oscillating between the two regimes.
