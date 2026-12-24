# All spread-out increment laws

Suppose increments have mean zero and finite positive variance, and some convolution power of their distribution has a nonzero absolutely continuous component. Then the logarithmic exponent for weakly increasing subsequences is $3/4$, in expectation and almost surely. This includes every density and mixtures with atoms. It is enough to prove the assertion when the increment law itself has a nonzero absolutely continuous component. For an $m$-fold convolution, the lower bound follows by taking every $m$th observation and the upper bound by summing over the $m$ residue classes.

Write the law as $p\nu+(1-p)\mu$ for $0<p<1$ and a probability law $\nu$ with bounded density supported on a bounded interval. Such a component is obtained by truncating the absolutely continuous part both in location and in density. Use iid labels to implement the mixture.

For the lower bound, take observations immediately after successive increments labeled $\nu$. The block sums between these times are iid of mean zero and finite positive variance by Wald's identities, since the increments with their labels are iid and the waiting time is geometric of mean $1/p$. The block sum law has bounded density since it is a mixture of convolutions $\mu^{*(j-1)}*\nu$. By [the bounded-density lower bound](heavy.md), the logarithmic exponent is at least $3/4$ on this subsequence. Almost surely at least $pn/2$ observations are available eventually, by the strong law. The same lower exponent follows for the expectation, using the probability bound at each fixed exponent loss.

For the upper bound use the normalization and notation of [the occupation proof](clock.md) and [the fine-bin argument](../../p5b-continuous-increments.md). Let $M$ be the number of fine bins per unit as in that argument, and choose $k=\lceil C\log\log n\rceil$ with $C$ large enough that $(1-p)^k\le1/M$. The $k$-step law is a sum of two subprobabilities. The part with at least one label $\nu$ has a density $g_k$ with
$$
 \sum_{j\in\mathbb Z}\operatorname*{ess\,sup}_{[-j-2,-j+2]}g_k\le C_0
$$
uniformly in $k$. Indeed condition on the labels, single out one $\nu$ factor, and use that any translate of its bounded compactly supported density satisfies this estimate uniformly. Integrate over the other increments and the labels. The remaining part $\beta_k=(1-p)^k\mu^{*k}$ has total mass at most $1/M$.

Apply the predictable schedule proof separately to observation times in each residue class modulo $k$, omitting the first observation in each class. At a trial aiming for a bin $B\subset[z,z+1)$, use the past through $S_t$ for the observation $S_{t+k}$. Then
$$
 \mathbf P_t\{S_{t+k}\in B\}
 \le \frac{C}{M}\sum_{j\in\mathbb Z} a_j K(S_t-z-j),
 \qquad
 a_j=\operatorname*{ess\,sup}_{[-j-2,-j+2]}g_k
       + M\beta_k([-j-2,-j+2]).
$$
Use $j=\lfloor S_t-z\rfloor$ and positivity of $K$ on $[0,1]$. These $a_j$ have uniformly bounded sum. Thus the budget is at most $CF_H/M$ in each class, using the **original** occupation score on all $n$ times, since a monotone schedule on any subset of times extends monotonically to the rest. The trials in each class advance by $k$ steps, as required for the conditional exponential argument. The extra union bound over $k$ classes is negligible. Summing the resulting bounds and reinstating the omitted observations gives
$$
 \mathbf E L_n\ll k\sqrt n M\le\sqrt n(\log n)^{3/4}(\log\log n)^{O(1)}.
$$
The [stopping argument](../../p5a-centered-walks.md) yields the almost sure upper exponent.
