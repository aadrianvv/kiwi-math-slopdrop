# The conditional count of invariant sets

This supplement uses the notation and hypotheses of the [periodicity draft](../../results/enumerative-combinatorics/r131-ewens-invariant-sets/PROOF.md). The target is a further distributional result. Burnette's Corollary 3.5 treats the subcritical interval $\theta<\lambda/2$. Here $\lambda/2<\theta<\lambda$, including uniform permutations, with permutation size tending to infinity first.

**Proposed theorem.** Along any sequence $k\to\infty$ with $\{\log_2 k\}\to t$, the conditional law of $I_k$ given $I_k>0$ converges in total variation to a probability law on positive integers. If $J_t$ has this law then, uniformly in $t$,

$$
\Pr(J_t>x)\asymp_\theta x^{-c}\log x\qquad (x\ge 2).
$$

Thus $\mathbb E J_t^a$ is finite exactly for $a<c$. This concerns moments of the limit. No uniform integrability of the original counts is assumed.

## 1. Marking solutions

For a fixed $0<s\le1$ let $r_L(y)$ count the subsets of the lower bins through $L$ summing to $y$, and put $a_L=L-B'_L$. Define

$$
T_L(s)=2^{-a_L}\sum_y[1-(1-s)^{r_L(y)}],\qquad T(s)=\lim_L T_L(s).
$$

The summand is subadditive in the count, so adding each new variable decreases the normalized sum weakly. Also $T_L(1)=T_L$ and $0\le T_L(s)\le\min(s,T_L)$. Write $F_\theta(t;s)$ for (4) of the main draft with $T$ replaced by $T(s)$.

We claim that the asymptotic equivalent for $p_\theta(k)$ in the main draft holds with the left side replaced by $\mathbb E[1-(1-s)^{I_k}]$ and the coefficient by $F_\theta(t;s)$ along the given sequence. This expectation is the chance of hitting at least one independently marked solution, each marked with probability $s$. The upper bound (2) still applies. For (3) we need a marked version of GS Proposition 12.1. We give details, since independently marking each *small sum* globally could introduce dependencies among solutions using that same sum.

Temporarily adopt GS §§11–12 notation, using $V$ for their large integer parameter. Condition on the walks, the jump frequencies and the small and large entries as in GS Lemma 12.2. Write $a=\sum_{i\le L} b_i$, $S=\Sigma(A_{\rm small})$, $K=|S|$, $\tau=K/2^a$. Use the separation condition there and assume $\tau\ge V^{-1/3}$. Its failure probability is negligible by the proof of GS Lemma 12.3, which bounds the expected normalized collision count by $O(2^{T_{\rm GS}})$ with $T_{\rm GS}$ the positivity threshold. Equivalently apply Markov to (12.25) with threshold $V^{1/3}$. The hierarchy permits this loss. Also $a\ge L/2$ by positivity. For each small sum $y$ assign weight $w_y=1-(1-s)^{r(y)}$ using its small-subset multiplicity, so $s\le w_y\le1$. Write $\bar w=K^{-1}\sum_S w_y$.

For $\ell\le\ell_*$ separated central targets $x_i$ as in GS (11.11)–(11.12), consider all tuples of medium representations, one per target, with respective residuals $y_i\in S$. Count them with expected counting measure $\nu$ on $S^\ell$, averaging over medium entries only. GS Lemma 11.4 applied to any $H\subseteq S$ of size at least $2^a/V$ says

$$
\nu(H^\ell)=(1+O(V^{-1/4}))(|H|/K)^\ell A,\qquad
A=\left(\tau 2^{\sum_{i\le n+1-t_{\rm GS}}b_i}\right)^\ell\prod_i g(x_i),
$$

where $t_{\rm GS}$ is the jump index and $g$ the Gaussian in GS (11.10).

First select $H$ by independent fair coins. The average of the left side counts a tuple with $j$ distinct residuals with weight $2^{-j}$. On the right $(|H|/K)^\ell$ has expectation $2^{-\ell}+O(\ell K^{-1/2})$ by Lipschitz continuity. The excluded small sizes cost $O(A/K)$ by Chebyshev and $\nu(S^\ell)\ll A$. Hence the $\nu$-mass of tuples with repeated residuals is $O(2^\ell(V^{-1/4}+\ell K^{-1/2})A)$, by subtracting $2^{-\ell}\nu(S^\ell)$. Next select $H$ independently with probabilities $w_y$. The same averaging gives $\bar w^\ell A$ up to $O_s((V^{-1/4}+\ell K^{-1/2})A)$. Off the repeated-residual tuples the selection probability equals $\prod_i w_{y_i}$. It follows that

$$
\int\prod_i w_{y_i}\,d\nu=(1+O_s(V^{-1/8}))\bar w^\ell A.
$$

Here $V$ is sufficiently large after $\ell_*$ and $s$ are fixed, absorbing $2^\ell s^{-\ell}$ and using $K\ge 2^{L/2}V^{-1/3}$.

For distinct large choices producing these targets, different full solutions carry independent marks even at equal residuals. The displayed weighted product counts tuples of successful medium choices in expectation. Replacing the count by the probability of simultaneous success has error bounded by the unweighted multiple-representation error at the end of the GS proof of Lemma 11.2. Indeed the two quantities agree when every target has at most one medium representation, and on the remaining event the unweighted product bounds the discrepancy. GS Lemma 11.5 and (11.15) make this error $O(V^{-1/4} A)$, absorbed as above.

Consequently (12.3) and (12.4) hold for successful choices with $\tau$ replaced in (12.4) by $\tau\bar w$. The comparison with the auxiliary unmarked set at $n'=n-L$ in (12.6)–(12.10) gives that same replacement in (12.10). The Bonferroni and second-moment arguments of GS Lemma 12.2 use only approximate factorization and small individual probabilities, the latter bounded by their unmarked values. They therefore give the same exponential formula with this new intensity. For (12.30) bound a marked hit outside the central range by the expected number of **all** off-central representations in GS Lemma 12.5 with lower index 1. Include zero in the residual interval $[0,2^{-n}k]$, which leaves the point-probability estimate unchanged. A marked off-central hit can coexist with an unmarked central hit. Elsewhere in (12.26)–(12.33) the omitted events remain bounded by the original unmarked errors, and the linear factor $\tau$ in (12.27) and (12.31) becomes $\tau\bar w\le1$. Equations (12.34)–(12.45) concern the upper statistic and coupling of the small bins. For the fixed-prefix limit it suffices to couple the finitely many uniforms at fixed $L$ almost surely as $H_k/n$ tends to $b$, since no uniform hits a limiting interval endpoint with positive probability. The modified statistic agrees with $T_L(s)$ when the small entries couple exactly and is bounded by one on failure. This proves the claimed marked version, with error tending to zero as $M\to\infty$ for fixed $s$. Applying the fixed-triple convergence and summation of the main draft proves our claim.

It follows that the conditional probability generating functions at $1-s$ tend to

$$
1-F_\theta(t;s)/F_\theta(t).
$$

The ratio tends to zero as $s\downarrow0$ by domination by the unmarked integrand. This gives tightness (use $1-(1-s)^j\ge1-e^{-1}$ for $j\ge1/s$) and uniqueness of every subsequential limit by generating functions. On a countable discrete space this gives total variation convergence.

## 2. The extra logarithm

By the bounded positive periodization in the main draft and (1),

$$
F_\theta(t;s)\asymp_\theta\int T(s)^c\,dV.
$$

We show the integral has order $s^c\log(1/s)$. In the following, $V_m$ denotes the lower stratum measure of the main draft.

First $V_m(1)\asymp1$ uniformly in $m$. Under the ordinary law start $Y=m+B'$ at $m$ and stop at its first nonpositive value, including time zero. The stratum mass is $h'(0)$ times the probability of landing at zero, by the cylinder rule at the first hit. Stopping occurs almost surely by GS Proposition 8.1. From any height $j>0$, conditional on crossing, the probability of landing exactly at zero is $\Pr(P=j+1)/\Pr(P\ge j+1)$ for $P\sim\mathrm{Pois}(1)$, bounded below uniformly by the factorial series. This proves both estimates.

For an upper bound take the first $A\log_2(1/s)$ strata, using $T(s)\le s$. On the remaining ones use $T(s)\le T$ and the polynomial times $2^{-cm}$ bound from §1 of the main draft. Any fixed $A>1$ works.

For a matching lower bound let $C_L=2^{-a_L}\sum_y r_L(y)^2$. Given the lower walk, reveal all variables except the last variable on which a pair of different subsets disagrees. If this variable is the $j$-th in bin $i$, the probability of equality is $O(2^{-i})$ by GS (5.8) or the harmonic interval definition. For each first subset at most $2^{a_{i-1}+j-1}$ second subsets have that last disagreement. Summing the geometric series gives

$$
\mathbb E(C_L\mid B')\ll1+\sum_{i\le L}2^{-B'_i}.
$$

Under $\omega'_m$ the integral of the number of visits to height $y\ge0$ of $Y$ equals $h'(y)$ times the ordinary expected visits before killing below zero. By the strong Markov property the latter is bounded by expected visits starting at $y$, at most $1+C(1+y)^3\sum_{i\ge1}i^{-3/2}$ by GS (8.10) at endpoint displacement zero. Thus $\int C_L\,dV_m\ll2^m$ uniformly in $L$, since $\sum_y2^{-y}(1+y)^4<\infty$.

The two-term Bonferroni inequality gives $T_L(s)\ge s-s^2 C_L/2$. Integrate and pass to the limit to get $\int T(s)\,dV_m\gg s$ whenever $2^m s$ is sufficiently small. Since $T(s)^c\ge s^{c-1}T(s)$ each such stratum contributes $\gg s^c$, proving the estimate.

Finally $\mathbb E[1-(1-s)^{J_t}]\asymp s^c\log(1/s)$ uniformly. Setting $s=1/x$ gives the upper tail bound, hence $\mathbb E[J_t\,1_{J_t\le x}]\ll x^{1-c}\log x$ by summation for $x\ge2$. Taking $s=\varepsilon/x$ gives

$$
\Pr(J_t>x)\ge \mathbb E[1-(1-s)^{J_t}]-s\mathbb E[J_t\,1_{J_t\le x}].
$$

For a sufficiently small fixed $\varepsilon$ the positive term dominates uniformly since $c<1$. This gives the lower bound and completes the proof.

## 3. When the conditional law oscillates

In fact for all but a locally finite set of $\theta$ the conditional law has **no single limit** without passing to phases. Define the positive smooth function

$$
P(v)=\int R^c g_c(v-\log_2 R)\,dU
$$

using zero integrand at $R=0$. Let $u=\log_2(1/s)$ and $A(u)=\sum_{m\le u}V_m(1)\asymp u$ for $u\ge1$. We have uniformly in $t$, as $s\downarrow0$,

$$
F_\theta(t;s)= C_\theta s^c\big(A(u)P(t+u)+O_\theta(\log(2+u))\big).
$$

Indeed by (4) the lower integrand after division by $C_\theta$ is $T(s)^cP(t-\log_2 T(s))$. The functions $x\mapsto x^cP(t-\log_2 x)$, extended by zero, are uniformly Hölder of exponent $c$ on $[0,\infty)$ by the derivative bound $O(x^{c-1})$. For $m\le u$ replacing $T(s)$ by $s$ thus costs $O((s^2 2^m)^c)$ after integration by §2 and Hölder's inequality. Summing costs $O(s^c)$. The next $B\log(2+u)$ strata cost $O(s^c\log(2+u))$ by the trivial estimate. Beyond them the polynomial times $2^{-cm}$ bound costs $O(s^c)$ for sufficiently large fixed $B$.

If the conditional law were independent of phase, then $F_\theta(t;s)$ would be proportional to $F_\theta(t)$ for all $s$. Sending $u$ to infinity along integers and then along half-integers would make $P(t)$ and $P(t+1/2)$ both proportional to $F_\theta(t)$. Their equal integrals force equality, so $\widehat P(1)=0$. But this coefficient is $\Gamma(1-z_1)M_R(z_1)/(b z_1)$, nonzero outside a locally finite exceptional set by the same argument as in the main draft. Every phase is attainable by a sequence of integer $k$ tending to infinity, giving the assertion.
