# Filling the sparse near-one stable window

This note fills the $`c=0`$ gap left by the [finite critical fluctuation proof](FINITE-STABLE.md). The [compound-Poisson regime](COMPOUND-POISSON.md) is separate.

Let $`L_{n,1-q}`$ be the LIS length in the recursive separable permutation. Assume $`q=q_n\to0`$, $`h=nq\to\infty`$, and $`q\log^2 n\to0`$. Then
```math
 \frac{n-L_{n,1-q}}{nq}-\frac12\log(nq)
 \quad\Longrightarrow\quad
 \mathcal S+\frac{\gamma+2\log2-1}{2},
 \tag{1}
```
where $`\mathcal S`$ has characteristic exponent $`\frac12\int_0^\infty(e^{itx}-1-itx\mathbf1_{x\le1})\,dx/x^2`$. In particular, combined with the separate time-dependent finite critical calculation, for every $`nq_n\to\infty`$ and $`q_n\log n=c_n\to c\in[0,\infty)`$,
```math
 \frac{e^{c_n/2}L_{n,1-q_n}/n-1}{q_n}-\frac12\log(1/q_n)
 \ \Longrightarrow\
 -\mathcal S+\frac{1-\gamma}{2}-\log 2-\frac{\log(3/2)}4c.
 \tag{2}
```
The mean expansion and the stationary-then-bias calculation are not assumed for (1).

## 1. Raw minima and nesting error

Use the uniform priority edge representation and the same notation $`M_v=\min(\text{two child sizes})`$ as in the [bounded-negative-sign proof](COMPOUND-POISSON.md). Let $`B_v`$ be independent Bernoulli($`q`$) marks for negative signs. Raw loss $`R=\sum B_v M_v`$ bounds the actual loss $`n-L`$ from above. Their difference is at most
$`\sum_{v}\sum_{w \text{ strict ancestor of }v}B_v B_w M_v`$,
by telescoping the true child-score losses. The deterministic bound $`\sum_v M_v\le n\log_2 n`$ follows by charging each split to leaves in its smaller child. The expected maximum depth is $`O(\log n)`$: at a uniform split of size $`m`$ the mean sum of the squared child sizes is at most $`2m^2/3`$, so the expected sum of squared sizes at depth $`k`$ is at most $`n^2(2/3)^k`$. Thus
```math
 \mathbb E|R-(n-L)|=O(n q^2\log^2 n)=o(nq).
 \tag{3}
```

For a subtree of $`m`$ points the expected number of internal edges with $`M_v\ge j`$ is exactly
```math
 \left(\frac{m}{2j-1}-1\right)_+ .
 \tag{4}
```
Indeed only $`m-2j+1`$ edges can have two widths at least $`j`$, if this is positive; at any of them the central iid priority must exceed the $`2j-2`$ required neighbors, with probability $`1/(2j-1)`$. The sentinel edge convention on both sides is the same as in the bounded-sign calculation.

## 2. Compensated marked limit

For fixed $`n,q`$, retain the same global $`h=nq`$ in every subtree. For a measurable function $`f`$, piecewise continuous with finitely many discontinuities on compact subsets of $`(0,\infty)`$, and $`|f(x)|\le C_f\min(x^2,1)`$, define $`A_f(m)=q\sum_{v\text{ in subtree}} f(M_v/h)`$. The expected weighted empirical measure has tail, by (4),
```math
 \mathbb E\Big[q\,\#\{v:M_v/h>x\}\Big]
 =q\left(\frac m{2\lfloor hx\rfloor+1}-1\right)_+
 \le C\frac{m/n}{x+h^{-1}}.
```
This implies $`\mathbb E|A_f(m)|\le C'_f m/n`$: integrate the bound against $`2x\,dx`$ up to one for the quadratic part and use the tail at one. It also makes small $`x`$ and large $`x`$ negligible in the weighted integral, respectively with bounds of order $`(m/n)\epsilon`$ and $`(m/n)/M`$. If $`m/n\to u>0`$, the tail converges at every $`x>0`$ to $`u/(2x)`$, since $`h\to\infty`$, $`h/n=q\to0`$. Consequently
```math
 \mathbb E A_f(m)\longrightarrow \frac u2\int_0^\infty f(x)\,\frac{dx}{x^2}.
 \tag{5}
```
Vague convergence on compact subsets follows from tail convergence and the continuous limit measure, including for the piecewise continuous tests used below. The stated bounds outside compacts justify the full integral.

For any $`m`$, $`\operatorname{Var} A_f(m)=O_f((m/n)^2)`$ (use squared complex modulus when needed). Indeed in the Doob martingale revealing uniform splits in depth order, an increment at a vertex with $`s`$ leaves has root toll $`q f(M_v/h)`$ and the two child expected tolls minus the parent expectation. All have total modulus at most $`C_f s/n`$, because $`q|f(M_v/h)|\le C_f q M_v/h\le C_f s/n`$ and the expectation bound above is linear in the size. Different vertices at the same depth are conditionally independent; the conditional mean increments are zero. Sum the squared bounds using the squared-size contraction $`2/3`$.

Expose a fixed generation $`k`$ of the size-$`n`$ tree. Coupling its uniform integer splits with uniform fractions, its subtree proportions converge almost surely to the positive continuous split masses at that finite depth; their sum is one. The top finitely many tolls vanish, since all are $`O(q)`$. By (5) the conditional expected tail total converges to $`\frac12\int f(x)\,dx/x^2`$, and its conditional variance is bounded by $`C_f\sum (m_v/n)^2`$, of expectation at most $`C_f(2/3)^k`$. First send $`n\to\infty`$, then $`k\to\infty`$. Thus $`A_f(n)`$ tends in probability to that deterministic integral.

We also need an unmarked compensator that diverges logarithmically:
```math
 C_n=\frac1n\sum_v M_v\mathbf1_{\{M_v\le H\}},\qquad H=\lfloor h\rfloor.
```
For size $`m`$ write its expectation as $`(m/n)\phi_H(m)`$. By (4) and truncating integer first moments,
```math
 \phi_H(m)=
 \begin{cases}
  \displaystyle \sum_{j=1}^{H}(2j-1)^{-1}-\frac{H}{2H+1},&m\ge2H+1,\\
  \displaystyle \sum_{j=1}^{\lfloor m/2\rfloor}(2j-1)^{-1}
                      -\frac{\lfloor m/2\rfloor}{m},&m\le2H .
 \end{cases}
```
These formulas use the exact identity
```math
 \sum_v M_v\mathbf 1_{\{M_v\le H\}}
 =\sum_{j=1}^H\#\{v:M_v\ge j\}-H\#\{v:M_v\ge H+1\}.
```
In particular, for $`1\le j\le m`$ the absolute difference $`|\phi_H(m)-\phi_H(j)|`$ is at most $`C(1+\log(m/j))`$: the odd harmonic sum cuts off at $`\min(H,\lfloor m/2\rfloor)`$, and both subtracted terms are between zero and one half. The conditional mean of a parent of size $`m`$ differs from the sum of the two child expectations by at most $`C m/n`$, by weighting those log bounds with $`j/m`$ and $`1-j/m`$ and using bounded binary entropy. The root toll is also at most $`m/(2n)`$. The centered conditional increment at a node is the root toll plus the two child expected compensators minus the parent expectation; its magnitude is $`O(m/n)`$ at size $`m`$. Increments within a depth are independent given the preceding splits, and distinct martingale generations are orthogonal. Summing the squared bounds over depths, using the $`2/3`$ contraction for expected sums of squared sizes, gives the variance bound $`C(m/n)^2`$ for a subtree compensator.

Expose a fixed generation. Its positive limiting subtree proportions ensure that all its finitely many sizes exceed $`2H+1`$ eventually, because $`H/n\to0`$. The conditional expectation of their compensators is then exactly $`\phi_H(n)`$, since their sizes sum to $`n`$. The finitely many earlier actual tolls are at most $`H/n=o(1)`$ each. As before the conditional tail variance has expectation $`O((2/3)^k)`$. Consequently
```math
 C_n-\left(\frac12\log h+\frac{\gamma+2\log2-1}{2}\right)\longrightarrow0
 \quad\text{in probability}.
 \tag{6}
```
Here the odd harmonic asymptotic and $`H/(2H+1)\to1/2`$ have been used. The exact *uncompensated* raw mean from (4) is
```math
 \frac{\mathbb E R}{nq}
 =\sum_{j=1}^{\lfloor n/2\rfloor}\frac1{2j-1}-\frac{\lfloor n/2\rfloor}{n}
 =\tfrac12\log n+\tfrac12(\gamma+\log2-1)+o(1).
```
The stable centering is the truncated compensator in (6), not this full mean: their deterministic difference is $`\frac12\log(1/(2q))+o(1)`$.

Given the whole split tree, the characteristic exponent of $`R/h-C_n`$ is
```math
 q\sum_v \big(e^{itM_v/h}-1-it(M_v/h)\mathbf1_{M_v\le h}\big)
       +O\!\left(q^2\sum_v|e^{itM_v/h}-1|^2\right).
```
The two kernels satisfy the bound used in (5). The first sum converges in probability to the exponent of $`\mathcal S`$; the error has expectation $`O_t(q)`$. The conditional characteristic functions are bounded by one, so their averages converge to the same limit; the continuity theorem gives $`R/h-C_n\Rightarrow\mathcal S`$. Equations (3) and (6) prove (1).

## 3. Connect to the critical finite-size proof

Under the hypotheses of (1), $`c_n=q\log n\to0`$ and $`c_n^2/q\to0`$. Therefore
```math
 \frac{e^{c_n/2}L_{n,1-q}/n-1}{q}-\frac12\log(1/q)
 =\frac12\log(nq)-\frac{n-L_{n,1-q}}{nq}+o_{\Pr}(1).
```
For the multiplicative error, $`e^{c_n/2}-1=O(c_n)`$ and (1) gives $`(n-L)/(nq)=O_{\Pr}(\log(nq)+1)`$, so $`c_n \log(nq)\le q\log^2 n\to0`$. This gives exactly (2) at $`c=0`$.

On a subsequence where $`c_n\to0`$ but $`q\log^2 n`$ is bounded below by a positive constant, $`\log n/\log(1/q)\to\infty`$. The finite stable proof originally stated at $`c>0`$ works without change on any such subsequence with $`c=0`$. Its mean inversion uses only $`g_n,B_q(\log n)\to b=e^{-c/2}>0`$, $`q\log n=O(1)`$, and $`\log n/\log(1/q)\to\infty`$: these keep the local derivative estimates in their valid time range. The stopped-discrete-tree comparison uses the same log-size separation to dominate all fixed powers of $`q^{-1}`$ by $`n`$. Its finite-time mean calculation also remains valid, with late $`q^2\log n=o(q)`$. From any sequence with $`c_n\to0`$, a further subsequence has $`q\log^2 n`$ converging in the compactification $`[0,\infty]`$. The two arguments give the same limit on each such further subsequence, proving the unified conclusion. Cases $`c>0`$ were already covered by the separate finite stable proof. Cases $`nq=O(1)`$ instead have the compound-Poisson limit when $`nq`$ converges; they are not subsumed by (1) or (2).

See the [compound-Poisson proof](COMPOUND-POISSON.md) for the prior connection between the unmarked width statistic and the Sackin and Colless indices.
