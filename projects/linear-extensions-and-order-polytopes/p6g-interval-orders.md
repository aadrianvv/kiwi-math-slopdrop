# The exponential constant for random interval orders

Let $(U_i,V_i)$ be independent pairs of independent uniform variables on $[0,1]$. Write $a_i=\min(U_i,V_i)$ and $b_i=\max(U_i,V_i)$. The interval order $P_n$ has $i<_{P_n} j$ precisely when $b_i<a_j$. For its number $e(P_n)$ of linear extensions, we propose
$$
 \lim_{n\to\infty} (e(P_n)/n!)^{1/n}=1/4\quad\text{almost surely}.
$$
This answers the last question in [McDiarmid, Penman and Iliopoulos, §7, p. 18](https://arxiv.org/pdf/1603.02901#page=18). Their Theorem 11 gives upper and lower bounds on the exponential scale. See the [historical notes](supporting/extensions/PRIOR.md).

## A union of boxes

Almost surely the sampled endpoints are all distinct. The volume of feasible labels $y_i\in[0,1]$, with $y_i\le y_j$ for $i<_{P_n}j$, is $e(P_n)/n!$ by sorting. It is the volume of the union over nondecreasing $F:[0,1]\to[0,1]$ of boxes
$$
 \prod_{i=1}^n [F(a_i),F(b_i)].
$$
Indeed any such box is feasible. Conversely, for feasible labels take $F(x)=\max(\{0\}\cup\{y_j:b_j\le x\})$. Then $F(b_i)\ge y_i$, and $F(a_i)\le y_i$ by the interval order.

## The logarithmic energy bound

If $X,Y$ are independent with a common distribution on $[0,1]$, then
$$
 \mathbf E\log|X-Y|\le -\log4,                                           \tag{1}
$$
including $-\infty$ as a possibility. Equality holds for the arcsine law, the law of $F_*(U)$ with $U$ uniform and $F_*(u)=(1-\cos(\pi u))/2$.

For a short proof, write $X=(1-\cos\theta)/2$ for a random angle with an independent fair sign, and similarly $Y=(1-\cos\phi)/2$ independently. Then
$$
 |X-Y|=\tfrac14 |1-e^{i(\theta-\phi)}|\,|1-e^{i(\theta+\phi)}|.
$$
The two chord lengths have the same law. For $0<r<1$, the expected log of the regularized chord is
$$
 \mathbf E\log |1-r e^{i(\theta-\phi)}|
   =-\sum_{k\ge1}\frac{r^k}k|\mathbf E e^{ik\theta}|^2\le0 .
$$
Since $|1-r e^{it}|^2=(1-r)^2+r|1-e^{it}|^2$, the expected log of the original chord is at most $-\tfrac12\log r$. Send $r\uparrow1$. For the arcsine law the signed angle is uniform on the circle, the series vanishes and passage to the limit follows by dominated convergence, as $\log|1-e^{it}|$ is integrable. This proves (1).

Using the single box $F_*$ and the strong law gives
$$
 \liminf_n n^{-1}\log(e(P_n)/n!)\ge -\log4
$$
almost surely.

## Matching upper bound

Fix $q\ge1$. Round $F$ at each endpoint down to a multiple of $1/q$. There are at most $\binom{2n+q}{q}$ such monotone records. Each can be extended to a nondecreasing $G:[0,1]\to[0,1]$, and all associated boxes are contained in the single box with intervals $[G(a_i),G(b_i)+1/q]$. Thus
$$
 n^{-1}\log(e(P_n)/n!)\le o_n(1)+
 \sup_G n^{-1}\sum_{i=1}^n\log(|G(U_i)-G(V_i)|+1/q).                    \tag{2}
$$

For each fixed $q$ the averages converge to their expectations uniformly over monotone $G$. To see this, on a fixed uniform grid with $m$ cells, round the values of $G$ at grid points down to multiples of $1/m$. The rounded left endpoint and the rounded right endpoint plus $1/m$ bracket $G$ on each cell with total integrated gap at most $2/m$. The log in (2) is $q$-Lipschitz in each argument. The strong law for the finitely many bracketing functions, their gaps and the corresponding log functions therefore bounds the limiting supremum of the absolute deviations by $8q/m$. Let $m\to\infty$. These statements hold simultaneously for all positive integers $q$.

The limsup in (2) is consequently bounded by
$$
 \sup_\mu \iint\log(|x-y|+1/q)\,d\mu(x)d\mu(y)
$$
over probability laws on $[0,1]$. As $q\to\infty$ these suprema decrease to a value at most $-\log4$. Indeed take a weakly convergent subsequence of optimizing laws by compactness, with limit $\mu$. For any fixed $p$ and $q\ge p$, upper bound the kernel by the continuous one with $1/p$ and pass to the weak limit. Then let $p\to\infty$ by monotone convergence applied to the difference from $\log2$ and use (1). This proves the matching upper bound and the assertion. $\square$
