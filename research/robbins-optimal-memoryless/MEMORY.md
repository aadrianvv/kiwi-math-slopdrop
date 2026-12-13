# A uniform finite-memory algorithm for Robbins' expected-rank problem

*Research draft, 13 December 2026. Proposed proof, pending independent review.*

## The question and the guarantee

Let $U_1,\dots,U_n$ be independent uniforms on $[0,1]$, observed sequentially without recall. Use the convention that smaller is better. A rule must stop on one draw by time $n$. Write $R_i=\#\{j:U_j\le U_i\}$ and $V_n=\inf_\tau \mathbb E R_\tau$, where all the past observations may be used. The infimum is attained by finite backward induction.

Bruss, [*What is known about Robbins' problem?* (2005), §8(iii), pp. 118–119](https://doi.org/10.1239/jap/1110381374), asks for an $\varepsilon$-optimal algorithm remembering at most $n(\varepsilon)$ observed points, for every $n$. We use the minimization convention, namely expected rank at most $V_n+\varepsilon$. The observation count is not the size of the offline program.

**Theorem.** For every rational $0<\varepsilon\le1$ there is an explicit deterministic algorithm, for every $n$, with expected rank at most $V_n+\varepsilon$. Apart from the prescribed horizon and the current time, its persistent observation history consists solely of at most
$$
m=O\big(\varepsilon^{-2}\log(2/\varepsilon)\big)
$$
quantized past scores. There are no observation times, other history statistics, or exact real numbers in the stored history. It takes $O(\varepsilon^{-2}\log^2(2/\varepsilon))$ bits. The strategy table can be computed using rational arithmetic in polynomial time in $n$ at each fixed $\varepsilon$. This does not claim polynomial dependence on $1/\varepsilon$.

Retaining the best few quantized scores is not itself new. [Brice, Bruss, Majumdar and Raskin, §§4–7](https://arxiv.org/abs/2608.27419), study finite-state approximations and restricted histories numerically. [Goldenshluger and Malinovsky, pp. 3–4 and §5, item 3](https://arxiv.org/abs/2610.33701) repeat the three questions of Bruss, answer the optimal-strategy question (ii) and discuss fixed-memory approximation as a further direction. [Gnedin, §3 and Proposition 10](https://arxiv.org/abs/0705.2976) uses truncations of rank loss in the Poisson problem. The issue here is **uniform** error for the original unbounded loss. Simply clipping rank can hide costly failures. Instead, use a different loss for large scores, with no clipping there.

## 1. An error bound simultaneous over all rules

Write $x_i=nU_i$ and fix integer $B\ge1$, $m=2B$, and rational $0<\eta\le1/2$. For the high scores define
$$
Z_H=\sum_{i:x_i>B} (|R_i-x_i|-\eta x_i)_+ .
$$
No independence of the selected index is needed. Conditional on $x_i=x$, the rank has law $1+\mathrm{Bin}(n-1,x/n)$. For $\theta=\eta/2$, using $e^{\pm\theta}-1\mp\theta\le\theta^2$ gives
$$
\mathbb E[\exp(\pm\theta(R_i-x))\mid x_i=x]
\le \exp(\theta+\theta^2 x).
$$
Since $u_+\le e^{\theta u}/\theta$, integrating against the expected counting measure of all $n$ scores, which is **Lebesgue measure** on $[0,n]$, yields
$$
\mathbb E Z_H
\le \int_B^\infty \frac{2e^\theta}{\theta} e^{-\eta^2 x/4}\,dx
\le 32\eta^{-3} e^{-\eta^2 B/4}.
$$
For low scores put $C=\#\{i:x_i\le B\}$ and $Z_L=(C-m)_+$. The mean of this binomial is at most $B$, so
$$
\mathbb E Z_L\le 2\mathbb E e^{(C-2B)/2}
\le 2 e^{B(e^{1/2}-2)}\le2e^{-B/4}.
$$
In particular $\mathbb E(Z_H+Z_L)\le \Delta:=34\eta^{-3} e^{-\eta^2 B/4}$.

Choose a mesh $h=1/q$, $q$ a positive integer. On $[0,b]$, $b=\min(B,n)$, round scores up to the nearest positive mesh point (the convention at zero does not matter). Both endpoints are aligned. Define the surrogate loss of choosing a score $x_i$ by
$$
L_i =
\begin{cases}
\min(m,\#\{j:x_j\le\lceil x_i/h\rceil h\}),&x_i\le B,\\
(1+\eta)x_i,&x_i>B.
\end{cases}
$$
The expected number of unordered pairs of low scores in a common bin is $\binom{n}{2}(b/h)(h/n)^2\le Bh/2$. Denote this count by $D$. For every sample simultaneously, except on the null event of exact ties or zero,
$$
R_i\le L_i+Z_H+Z_L,\qquad
L_i\le R_i+D+Z_H+2\eta x_i\mathbf 1_{\{x_i>B\}}.
\tag{1}
$$
Indeed, the low bin may charge other scores in the same bin, and the cap can miss at most $Z_L$. At high scores (1) follows from the definition of $Z_H$. The bound involves no exceptional event multiplied by the horizon.

For an optimal original rule $\tau_*$,
$$
(1-\eta)\mathbb E[x_{\tau_*}\mathbf 1_{\{x_{\tau_*}>B\}}]
\le V_n+\Delta .
\tag{2}
$$
Here $V_n\le3$: accept the first $U\le 2/(k+1)$ with $k$ draws left, including the current draw. The probability of reaching that stage is $k(k+1)/(n(n+1))$, that of stopping there is $2k/(n(n+1))$, and the selected mean score on the unit scale conditional on this stop is $1/(k+1)$. Earlier rejected draws are independently uniform above their respective thresholds and thus each is less likely than a fresh draw to beat this choice. The expected rank is at most $1+(n-1)\sum_{k=1}^n 2k/[n(n+1)(k+1)]\le3$.

## 2. A finite Bellman recursion

The state $s$ stores the sorted bin labels of the $m$ smallest low scores seen so far, or all if fewer. On rejection of a low observation in bin $j$ append $j$ and truncate to the $m$ smallest entries, obtaining $s+j$. High rejections do not change the state. If $k$ observations remain and bin $j$ has right endpoint $y_j=jh$, set
$$
a_{k,s,j}=\mathbb E \min\{m,\ 1+\#\{i\in s:i\le j\}+\mathrm{Bin}(k-1,y_j/n)\}.
$$
The cap makes this the exact conditional surrogate loss of stopping, even with access to the full past and current values. Missing previous scores in bins up to $j$ imply the stored count there is already $m$.

With $F_k(s)$ the least conditional surrogate risk before seeing the next score, use
$$
F_k(s)=\frac{h}{n}\sum_{j=1}^{bq}\min\{a_{k,s,j},F_{k-1}(s+j)\}
+\frac1n\int_b^n\min\{(1+\eta)x,F_{k-1}(s)\}\,dx .
\tag{3}
$$
For $k=1$, remove continuation from the minima. The integrals are of affine functions cut at rational thresholds. Finite induction shows that (3) optimizes even among rules seeing every original score, since conditioned stop costs and rejection transitions use only the indicated information. This point permits comparison with the unrestricted $\tau_*$.

To control bit growth compute the table bottom up, rounding each newly computed entry **up** to a multiple of $\rho/n$ for rational $\rho>0$. Use the actions minimizing the two alternatives with the previously rounded continuation entries, always stopping at $k=1$. The true surrogate risk of this policy from each reachable state is at most the rounded entry, by induction. The rounded entries exceed the exact ones by at most $k\rho/n$, since the averaging and minima in (3) are nonexpansive in the supremum norm. Consequently the policy $\sigma$ has
$$
\mathbb E R_\sigma
\le V_n+2\Delta+Bh/2+\rho+
  2\eta\mathbb E[x_{\tau_*}\mathbf 1_{\{x_{\tau_*}>B\}}].
\tag{4}
$$
This follows by (1), surrogate optimality to within $\rho$, then (1) at $\tau_*$. The only original rule whose selected-score tail is needed on the right is an exact optimizer.

## 3. Explicit parameters

Take $\eta=\varepsilon/32$,
$$
B=\left\lceil64\eta^{-2}\lceil\log_2(1/\eta)\rceil\right\rceil,\qquad
q=\lceil B/\eta\rceil,\qquad \rho=\eta .
$$
Then $\Delta\le34\eta^{13}\le\eta$, and (2) bounds the expectation in (4) by $4$. Thus (4) is less than $V_n+\varepsilon$. For arbitrary positive real accuracy one can work with a smaller positive rational accuracy of the same order.

Only $m$ bin indices from $1,\ldots,Bq$ (with a padding symbol) need be remembered. For fixed accuracy the number of such states is bounded independently of $n$. There are $n$ time layers; for example one may directly sum the rational binomial probabilities, with denominators dividing $(nq)^{k-1}$. Each layer starts from rounded continuation entries of size $O(n+m+\rho)$, of polynomial bit length. Since the number of bins is fixed at fixed accuracy, elementary integer arithmetic before each rounding also uses polynomial time and bit length in $n$. The only current-observation operations needed online are comparisons to precomputed rational cutoffs. The deterministic clock and the read-only strategy table are not part of the stored data about past observations.
