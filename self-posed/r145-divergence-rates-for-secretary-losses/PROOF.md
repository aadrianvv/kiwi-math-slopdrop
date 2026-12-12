# Divergence rates for optimal expected rank loss

This note studies a further question about the [classical secretary models](../../results/analysis-probability-and-optimization/r077-finiteness-in-rank-dependent-optimal-stopping/PROOF.md). When the three classes have divergent expected loss, can their divergence be put on the same quantitative scale? The result here is our own extension. It is not a claim that the original authors posed the rate question in this form.

Let $V_n$ be the infimum of $\mathbb E q(R)$ over any one of the three classes of selection rules for $n$ iid uniform scores, where the rank $R$ runs from best ($1$) to worst ($n$). Selection of the last offer is compulsory if still waiting. For a nondecreasing loss $q(r)\ge1$ assume $\log q(r)=o(r)$ and
$$
 \sum_{r=1}^\infty \frac{\log q(r)}{r^2}=\infty .
$$
Take $g$ to be the continuous piecewise linear interpolation of $\log q(r)+1-1/r$ at positive integers, so $g$ is strictly increasing, unbounded and $g(x)=o(x)$. By integral comparison and integration by parts $\int_1^\infty g'(x)\,dx/x=\infty$. More generally any continuous, strictly increasing, locally absolutely continuous $g$ with $g(r)=\log q(r)+O(1)$ works. The bounded perturbation changes the logarithm of the optimal risk by $O(1)$, which does not affect the conclusion below since the logarithm tends to infinity by the finiteness criterion.

**Proposed theorem.** For all sufficiently large $n$ write $b_n=g^{-1}(\log V_n)$. For full information, rank-only information and memoryless thresholds alike,
$$
             \int_{b_n}^n g'(x)\frac{dx}{x}\longrightarrow 1.       \tag{1}
$$
This compares the losses on an integral scale. It does not assert ratio equivalence of the three risks.

For example, take $\log q(x)=g(x)=\lambda x/(\log x)^\alpha$ for large $x$, with $\lambda>0$ and $0<\alpha\le1$, using an increasing smooth extension at small $x$. Then
$$
 \log\log V_n=
 \begin{cases}
 \log n-(1/\lambda+o(1))(\log n)^\alpha & 0<\alpha<1,\\
 (e^{-1/\lambda}+o(1))\log n & \alpha=1 .
 \end{cases}                                                     \tag{2}
$$
Indeed $b_n\to\infty$ by (1). Substitution $y=\log x$ reduces the integral to that of $\lambda y^{-\alpha}(1-\alpha/y)$ between $\log b_n$ and $\log n$. For $\alpha<1$ the endpoints are asymptotic and their difference is $(1/\lambda+o(1))(\log n)^\alpha$. For $\alpha=1$ their ratio tends to $e^{-1/\lambda}$. Taking $\log g(b_n)$ proves (2).

## Time parametrization

For fixed $a>0$ and $T\in(0,1]$ choose the increasing function $x(t)$ on $0\le t\le T$ from
$$
 \int_{x(t)}^n g'(u)\frac{du}{u}=a(T-t).
$$
For all large $n$ it exists, $x(0)\to\infty$, and
$$
 g(x(t))-g(x(0))=a\int_0^t x(s)\,ds.                            \tag{3}
$$
Equation (3) follows by change of variables, or by integrating in the coordinate $g(x)$. At any fixed positive integral distance back from $n$ we have $x(t)=o(n)$ since the integral on $[cn,n]$ is bounded by $g(n)/(cn)=o(1)$ for fixed $0<c<1$. Likewise if $G\to\infty$ and $0<C_1<C_2$ are fixed, the integral between $g^{-1}(C_1G)$ and $g^{-1}(C_2G)$ tends to zero, being bounded by $(C_2-C_1)G/g^{-1}(C_1G)$. This justifies the bounded perturbation above. In the proof we therefore use the loss $\exp(g(R))$.

## Lower bound on the risk, allowing full information

Fix $0<\epsilon<1/10$ and choose $a=1+6\epsilon$ and $T=1$ but end the schedule a little earlier on the integral scale. More precisely replace the right side defining $x(t)$ by $\epsilon+a(1-t)$ on $[0,1]$. Thus (3) still holds and $x(1)=o(n)$. Put $x_i=x((i-1)/n)$ and $G=g(x(0))$.

Suppose a rule has mean loss at most $\exp(\epsilon G)$. Let $p_i$ be its probability of still waiting after $i$ observations, with $p_0=1$, and let $d_i$ be the probability it selects at observation $i$ with score at least $x_i/((1-\epsilon)n)$. Independence of the next observation gives
$$
 p_i\ge p_{i-1}(1-x_i/((1-\epsilon)n))-d_i.
$$
Write $L_i=\prod_{l=1}^i(1-x_l/((1-\epsilon)n))$. Uniformly for $i\le n$, by the left Riemann sum and (3),
$$
 -\log L_i\le \frac{1+o(1)}{1-\epsilon}\left((g(x_i)-G)/a+x_i/n\right)
 \le (1-3\epsilon)(g(x_i)-G)+o(1).
$$
Here $(1-3\epsilon)(1-\epsilon)(1+6\epsilon)>1$ for $0<\epsilon<1/10$.

Group the indices with $s\le g(x_i)<s+1$ for each integer $s\ge\lfloor G\rfloor$. For a nonempty group let $z=g^{-1}(s)$. The number of the entire sample with score less than $z/((1-\epsilon)n)$ has binomial law of mean $z/(1-\epsilon)$. Outside an event of probability at most $\exp(-c_\epsilon z)$ this number is at least $z$. Thus any selection counted by these $d_i$ has $g(R)\ge s$ there. Because the rule selects at most once, Markov gives
$$
 \sum_{i:\,\lfloor g(x_i)\rfloor=s}d_i
 \le e^{-c_\epsilon z}+\exp(\epsilon G-s).
$$
It follows that $\sum_i d_i/L_i=o(1)$ by summing geometric series starting at $\lfloor G\rfloor$, using $g(z)=o(z)$. Dividing the survival recursion by $L_i$ now yields $p_n/L_n\ge1-o(1)$, impossible. Therefore $\log V_n\ge\epsilon G$ for the interpolated loss, and
$$
 \limsup_n \int_{b_n}^n g'(u)\frac{du}{u}\le 1+7\epsilon.
$$

## Upper bound with restricted information

Use (3) without the extra offset, with $a=1-3\epsilon$ and $T=1-\epsilon$. Wait through the first $n-M$ observations, where $M=\lfloor nT\rfloor$. Number the remaining offers locally by $i=1,\ldots,M$, with original index $j=n-M+i$. Set $x_i=x(i/n)$ and again $G=g(x(0))$. Before the compulsory final observation, accept at score at most $(1-\epsilon)x_i/n$ for the memoryless rule, or initial rank at most
$$
 \left\lfloor (1-\epsilon)j x_i/n\right\rfloor
$$
for the rank rule. These thresholds increase weakly. The initial ranks of a random permutation are independent and uniform at each step on $\{1,\ldots,j\}$, by inserting each element into its rank among the preceding ones.

The probability $P_i$ of reaching local observation $i$ is at most
$$
 P_i\le\exp\left(-\frac{1-2\epsilon}{n}\sum_{l<i}x_l\right)
 \le\exp\left(-\frac{1-2\epsilon}{a}(g(x_i)-G)+1\right).
$$
Indeed the rounding loss per step is at most $1/j\le1/(\epsilon n)$, absorbed since $x(0)\to\infty$. The second inequality follows by the right Riemann sum with the last term removed, as $x_i/n\le1$. For $i<M$ the unconditional acceptance-test probability is at most $x_i/n$ and independent of reaching the step. The part of expected loss from selections with $R\le x_i$ is at most
$$
 \frac1n\sum_{i<M} x_i e^{g(x_i)} P_i
 \le C_\epsilon\exp\left(\frac{1-2\epsilon}{a}G\right),
$$
where $C_\epsilon$ may depend on $g$. Indeed, write $\delta=(1-2\epsilon)/a-1>0$, $g_i=g(x_i)$ and $x_0=x(0)$. By (3), $x_i/n\le(g_i-g_{i-1})/a+(x_i-x_{i-1})/n$. Therefore
$$
 \sum_{i<M}(x_i/n)e^{-\delta g_i}\le a^{-1}\int_G^\infty e^{-\delta u}\,du+1.
$$

The last step contributes at most $e^{g(n)}P_M$, bounded by the same form since $g(n)-g(x_M)\le a n(T-M/n)\le1$.

For larger ranks $r>x_i$, ignore survival. Conditional on final rank $r$ at step $j$, the probability of passing either test is at most $e^{-c'_\epsilon r}$ for large $n$. For the score cutoff this is the probability that a binomial of mean $(1-\epsilon)x_i$ is at least $r$. For the initial rank test the number of preceding better scores is hypergeometric with mean $(j-1)(r-1)/(n-1)$, uniformly $(1+o(1))jr/n$ because $j\ge\epsilon n$ and $r\ge x(0)\to\infty$. Apply the multiplicative Chernoff bounds. Each final rank occurs with probability $1/n$ at a given step. Thus the remaining cost summed over all steps is bounded by the convergent series $\sum_r\exp(g(r)-c'_\epsilon r)$.

We have $\log V_n\le C'_\epsilon G$ for both rules and hence also for full information. It follows that
$$
 \liminf_n\int_{b_n}^n g'(u)\frac{du}{u}\ge(1-3\epsilon)(1-\epsilon).
$$
Sending $\epsilon$ to zero proves (1).

## Scope

This extension uses only order statistics and elementary tail inequalities besides the original secretary model. The [literature notes](../../results/analysis-probability-and-optimization/r077-finiteness-in-rank-dependent-optimal-stopping/PRIOR.md) describe the checks for the finiteness problem. The integral rate concerns sublinear logarithmic losses with divergent series. Searches on exponential rank losses, including the citation list for Gianini–Samuels, did not turn up a corresponding general rate. The search was incomplete. This is an unrefereed proposal.
