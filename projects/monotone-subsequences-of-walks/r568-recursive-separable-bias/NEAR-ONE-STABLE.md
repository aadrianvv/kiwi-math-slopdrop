# Near-one fixed-size typical fluctuations are one-stable

This concerns typical small fluctuations after the fixed-size limit, distinct from the [quadratically weighted measure of rare order-one deficits](RARE-DEFECTS.md).

Let $`p=1-q`$, $`q\downarrow0`$, and let $`Z_q=D_p/\mathbb E D_p`$ be the unit-mean fixed-size recursive separable LIS limit in the pinned P5g theorem. Define $`\mathcal S`$ by the characteristic function
```math
 \mathbb E e^{it\mathcal S}
 =\exp\left\{\frac12\int_0^\infty
   (e^{itx}-1-itx\mathbf1_{x\le1})\,\frac{dx}{x^2}\right\}.
```
This is the spectrally positive one-stable law in the indicated deterministic centering convention. Then
```math
 \boxed{\quad
  \frac{Z_q-1}{q}-\frac12\log\frac1{2q}
   \ \Longrightarrow\ -\mathcal S .
 \quad}
```
The centering uses the cutoff at one in the compensation integral; moving that cutoff changes the deterministic shift. No convergence of normalized variances or means is asserted. This is a successive limit, not a result for varying $`p`$ at finite sizes.

## 1. Input and reduction to losses on a stopped split tree

Let $`\beta=\beta(1-q)`$ and $`\alpha=1-\beta`$. From the [endpoint](ENDPOINTS.md) and [second-moment](RARE-DEFECTS.md) arguments, we use only
```math
 \alpha=q/2+O(q^2),\qquad \operatorname{Var}(Z_q)=O(q).
 \tag{1}
```
For the first estimate it would suffice to have $`(\alpha/q-\tfrac12)\log(1/q)\to0`$. From [P5g §4](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/d91c67acd3553d9cb7e016c872d8412f7b0e637d/projects/monotone-subsequences-of-walks/p5g-separable-permutations.md) we use the fixed-size recursion: take a uniform split $`U`$, two independent copies $`Z',Z''`$ of $`Z_q`$, and return $`U^\beta Z'+(1-U)^\beta Z''`$ with probability $`1-q`$ and the maximum of these two summands with probability $`q`$.

On the binary tree split mass $`m_v`$ at each vertex $`v`$ into $`m_v U_v`$ and $`m_v(1-U_v)`$, with iid uniform split fractions, starting from $`m_\varnothing=1`$. Let $`B_v`$ be independent Bernoulli($`q`$) marks, indicating the maximum branch. The recursion supplies a consistent assignment $`Z_v`$ of scores with normalized law $`Z_q`$, by taking independent terminal values in each finite-generation recursion and using projective consistency. Thus $`S_v=m_v^\beta Z_v`$ satisfies
```math
 S_v=S_{v0}+S_{v1}-B_v\min(S_{v0},S_{v1}).
 \tag{2}
```
When conditioned on the split tree up to its first crossing of a mass threshold, the terminal $`Z_v`$'s are independent copies of $`Z_q`$. This follows in the finite-depth construction for each finite stopped tree, which reveals only ancestor split fractions, and hence in the consistent infinite construction. Likewise the two child scores and $`B_v`$ are independent conditional on the ancestral data and $`U_v`$.

We use an elementary size-biased counting identity. A random tag follows a child proportional to its mass. Along that route the retained fractions have density $`2u\,du`$ on $`(0,1)`$, independently from step to step, so negative log mass increments are iid rate-two exponentials. The renewal measure of their partial sums is $`\delta_0+2\,ds`$ on $`[0,\infty)`$ (the positive times are arrivals of a rate-two Poisson process). Thus for a tree starting with mass $`m`$, a nonnegative toll $`F(m_v,U_v)`$ satisfies
```math
 \mathbb E\sum_v F(m_v,U_v)=\mathbb E F(m,U)+
        2\int_0^\infty e^s \mathbb E F(me^{-s},U)\,ds .
 \tag{3}
```
Indeed at each depth the tag samples vertices with weights $`m_v/m`$, so the factor $`e^s`$ undoes that weight, and the split variable at the sampled vertex is fresh. This also holds for absolutely integrable complex tolls.

Take $`\delta=q^2`$, $`T=\log(1/\delta)`$, and stop all branches at their first mass at most $`\delta`$. Let $`\partial`$ be the stopping line and $`\mathcal I`$ the internal vertices with mass $`>\delta`$. By (3) the expected number of internal vertices is $`1+2\int_0^T e^s ds<\infty`$; thus this stopping line is finite almost surely, and its masses sum to one. Putting $`K_v=\min(U_v,1-U_v)`$, telescope (2):
```math
 Z_\varnothing=\sum_{v\in\partial}m_v^\beta Z_v
                 -\sum_{v\in\mathcal I} B_v\min(S_{v0},S_{v1}).
 \tag{4}
```

The first sum differs from $`\sum_{\partial}m_v^\beta`$ by $`o_{\Pr}(q)`$. Its conditional variance given the stopped split tree is at most $`Cq\sum_\partial m_v^{2\beta}\le Cq\delta^{2\beta-1}=o(q^2)`$. In the second sum, replace $`\min(S_{v0},S_{v1})`$ by $`m_v K_v`$. Since minimum is 1-Lipschitz in the sum of absolute coordinate errors and marks at the vertex are independent of its two child scores, the replacement costs at most
```math
 q\,\mathbb E|Z_q-1|\,\mathbb E\sum_{v\in\mathcal I}\sum_{i=0}^1 m_{vi}^\beta
   +q\,\mathbb E\sum_{v\in\mathcal I}\sum_{i=0}^1 (m_{vi}^\beta-m_{vi})
 =O(q^{3/2}T+q^2T^2)=o(q)
```
in $`L^1`$. Here $`\mathbb E|Z_q-1|=O(\sqrt q)`$ by (1), and the first inner expectation is $`O(T)`$ by (3) with $`\mathbb E[U^\beta+(1-U)^\beta]=2/(1+\beta)`$. For the second, conditional on $`m_v=e^{-s}`$, its expected summand is $`m_v[(2/(1+\beta))e^{\alpha s}-1]`$; the bracket is $`O(q(1+s)e^{\alpha s})`$ for $`s<T`$ by (1), and (3) yields $`O(qT^2)`$.

The frontier entropy is
```math
 -\sum_{v\in\partial}m_v\log m_v = T+\frac12+o_{\Pr}(1).
 \tag{5}
```
Indeed the mass-weighted average overshoot of the log-mass through $`T`$ has mean $`1/2`$ and variance at most $`1/4`$: the size-biased tagged overshoot has rate-two exponential law by Poisson memorylessness, and the tree average is its conditional mean. To see that this variance vanishes in the limit, first expose the split tree down to a fixed generation $`k`$. For small $`\delta`$, with probability tending to one, all its masses are above $`\delta`$. Conditional on this prefix, the overshoot averages in the subtrees are independent with mean $`1/2`$ and variance at most $`1/4`$ at their respective thresholds. The conditional variance of their weighted sum is at most $`\frac14\sum_{|v|=k}m_v^2`$, whose expectation is $`\frac14(2/3)^k`$. First send $`\delta\to0`$, then $`k\to\infty`$, to obtain (5).

Under the same size-biased tag, the expected mass-weighted remainder in the expansion $`m_v^\beta=m_v e^{\alpha(-\log m_v)}`$ is $`O(q^2T^2)=o(q)`$. In fact the tag reads $`-\log m_v=T+E_2`$ with $`E_2\sim\operatorname{Exp}(2)`$, and the absolute remainder divided by $`m_v`$ is at most $`\frac12\alpha^2(T+E_2)^2 e^{\alpha(T+E_2)}`$. With
```math
 A_q=\sum_{v\in\mathcal I}B_v m_v K_v ,
```
(1), (4) and (5) now give the reduction
```math
 \frac{Z_\varnothing-1}{q}=\frac T2+\frac14-\frac{A_q}{q}+o_{\Pr}(1).
 \tag{6}
```

## 2. Compensator at scale $`q`$

Define the split-tree functional
```math
 C_q=\sum_{v\in\mathcal I}m_v K_v\mathbf1_{\{m_vK_v\le q\}},
```
which is the conditional first-moment compensation for the jumps of $`A_q/q`$ of size at most one. Starting with mass $`m`$, its expectation $`\mu(m)`$ satisfies $`\mu(m)=m\phi(m)`$, where
```math
 \phi(m)=0\ (m\le\delta),\qquad
 \phi(m)=\frac14+\frac12\log\frac{\min(m,2q)}{\delta}\ (m>\delta).
 \tag{7}
```
Indeed $`K`$ has density two on $`(0,1/2)`$, so $`b(s)=\mathbb E[K\mathbf1_{\{sK\le q\}}]`$ is $`1/4`$ for $`s\le2q`$ and $`q^2/s^2`$ otherwise. Formula (3), including its root term, gives $`\mu(m)=m b(m)+2m\int_\delta^m b(s)\,ds/s`$ at $`m>\delta`$. Evaluating this integral cancels the contribution $`q^2/m`$ of the root when $`m\ge2q`$. In particular $`\mu(1)=\frac14+\frac12\log(2q/\delta)`$ for sufficiently small $`q`$.

The variance of the compensator of a subtree of mass $`m`$ is at most $`C m^2`$, with absolute $`C`$. To prove it, expose split variables in generations in the Doob martingale for this functional, using its finite expectation in (7). The conditional expectation increment for exposing a variable $`U`$ at current mass $`s>\delta`$ is
```math
 s K\mathbf1_{\{sK\le q\}}+\mu(sU)+\mu(s(1-U))-\mu(s),
```
of mean zero. It is bounded by $`Cs`$ since $`\phi`$ is nondecreasing and for $`0<u<1`$, $`\phi(s)-\phi(su)\le\frac14+\frac12|\log u|`$. When $`su>\delta`$ this follows directly from the ratio of the two minima in (7); otherwise $`\log(s/\delta)\le-\log u`$. Average these two inequalities with weights $`U,1-U`$ and use bounded binary entropy. Increments at one depth are independent given all earlier fractions. Summing the squared bounds over depths uses $`\mathbb E\sum_{|v|=k}m_v^2=m^2(2/3)^k`$ when the root mass is $`m`$. This proves boundedness in $`L^2`$ and hence the variance claim for the martingale limit, the actual compensator.

Expose the first $`k`$ generations for fixed $`k`$. As $`q\to0`$, almost surely all their finitely many masses exceed $`2q`$ eventually, and all their finitely many tolls vanish since each fixed product $`m_vK_v>0`$. By (7) the conditional expectation is then exactly $`\mu(1)`$ (the frontier masses sum to one). The conditional variance of the unexplored part is at most $`C\sum_{|v|=k}m_v^2`$. Sending $`q\to0`$ first and $`k\to\infty`$ second gives
```math
 C_q=\frac14+\frac12\log(2q/\delta)+o_{\Pr}(1).
 \tag{8}
```

## 3. Quenched jump limit

For any measurable $`f:\mathbb R_+\to\mathbb C`$ with $`|f(x)|\le C_f\min(x^2,1)`$, define on a subtree of mass $`m`$
```math
 M_{q,f}(m)=q\sum_{v\text{ in subtree}}f(m_v K_v/q).
```
The untruncated series is absolutely integrable. In fact by (3), substituting $`x=me^{-s}/q`$,
```math
 \mathbb E M_{q,f}(m)= q\,\mathbb E f(mK/q)+
       2m\int_0^{m/q}\mathbb E f(xK)\,\frac{dx}{x^2}.
 \tag{9}
```
The same expression with $`|f|`$ is bounded by $`C'_f m`$: use $`|f(x)|\le C_f x`$ for the root term and integrate with substitution $`z=xK`$ in the second term. For each fixed $`m>0`$, (9) converges to
$`2m\,\mathbb E K\int f(x)dx/x^2 =\frac m2\int f(x)dx/x^2`$.

The variance bound $`O_f(m^2)`$ follows by the same Doob martingale argument as for (7), now using $`|\mathbb EM_{q,f}(s)|\le C'_f s`$ and $`|q f(sK/q)|\le C_f s`$ to bound each centered increment by $`O_f(s)`$; for complex values use squared modulus. On exposing a fixed generation $`k`$, the top-level finitely many bounded $`q f`$ tolls vanish and the conditional tail mean tends to $`\frac12\int f(x)dx/x^2`$, since the masses sum to one. The conditional tail variance is $`O_f(\sum_{|v|=k}m_v^2)`$ and tends to zero in expectation as $`k\to\infty`$. Hence $`M_{q,f}(1)`$ converges in probability to this deterministic integral. Restricting its sum to $`m_v>\delta`$ has error $`O_f(\delta/q)`$ in expectation: for $`m_v\le\delta`$ use the quadratic bound on $`f`$, independence of $`K_v`$, and $`\mathbb E\sum_{m_v\le\delta}m_v^2=2\int_T^\infty e^{-s}ds=2\delta`$ by (3).

Condition on the split tree, and put $`x_v=m_v K_v/q`$. The characteristic function of $`A_q/q-C_q`$ under independent Bernoulli marks has exponent, expanding the individual logarithms at zero,
```math
 q\sum_{v\in\mathcal I}
       (e^{itx_v}-1-itx_v\mathbf1_{x_v\le1})
 +O\!\left(q^2\sum_{v\in\mathcal I}|e^{itx_v}-1|^2\right).
```
Both summand kernels satisfy the above bounds for each fixed $`t`$, and the error has expectation $`O_t(q)`$. Thus the conditional characteristic functions converge in probability, and by boundedness also in expectation, to the function defining $`\mathcal S`$. It is continuous at zero by dominated convergence in the integral, so the continuity theorem gives $`A_q/q-C_q\Longrightarrow\mathcal S`$. Finally (6) and (8) leave deterministic term $`T/2-\frac12\log(2q/\delta)=\frac12\log(1/(2q))`$, proving the statement.

## Scope

The score recursion and fixed-size law are for the [Féray–Rivera-Lopez recursive model](https://arxiv.org/abs/2306.04278), not the Brownian separable permuton. The stable law here arises from rare max-branch losses under an elementary uniform mass fragmentation; it does not concern the iid real-valued stable-increment walk. The one-fixed-size-limit-then-$`q\downarrow0`$ convention matters. The separate near-one defect measure gives a variance of order $`q`$, which is driven by rare larger losses and is compatible with the typical $`q`$-scale fluctuations after the logarithmic deterministic shift.

The one-stable family and the logarithmic fluctuation scale have close precedents in root-cluster percolation: see [Bertoin, Theorem 1, crediting Schweinsberg](https://arxiv.org/pdf/1305.4762#page=3) and [Berzunza Ojeda, Cai and Holmgren, Theorems 1.10–1.11](https://alea.impa.br/articles/v19/19-26.pdf#page=7). The [fixed-bias Mittag–Leffler law of Baur–Bertoin](https://arxiv.org/pdf/1501.01400#page=10) and the [leftmost-path law of Kuba–Panholzer](https://arxiv.org/pdf/1804.05150#page=8) are for preselected rather than maximizing continuations. The contribution here is the limit for the adaptive maximum objective, with the `min` loss and its corresponding constants, not a new stable distribution or a claim about root-cluster percolation.
