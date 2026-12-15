# The near-one finite-size law of large numbers for recursive separable LIS

This proof uses the finite Yule model, not a fixed-bias stationary-law limit. See the [overview](README.md) for the related successive limits.

**Theorem.** Let $`L_{n,p}`$ be the LIS length in the Féray–Rivera-Lopez recursive separable permutation with $`n`$ points and direct-sum probability $`p`$. If $`n\to\infty`$, $`q_n=1-p_n`$, and $`q_n\log n\to c\in[0,\infty)`$, then
```math
 \frac{L_{n,p_n}}n\ \longrightarrow\ e^{-c/2}
 \quad\text{in probability and in each finite positive mean power.}
```
If $`q_n\log n\to+\infty`$, the limit is zero. Equivalently, over $`0\le q\le1`$,
```math
 \sup_q \mathbb P\left(\left|L_{n,1-q}/n-e^{-q\log n/2}\right|>\epsilon\right)
 \longrightarrow0\quad\text{for every }\epsilon>0 .
```
The statement is for jointly varying $`p_n,n`$; it does not follow from a fixed-bias exponent with unspecified bias-dependent errors.

## 1. Mean evolution and a same-tree normalization comparison

Write $`Z_q(t)`$ for the score at time $`t`$ in the rate-one binary Yule tree, starting at one leaf of unit weight. It is constructed with a fixed probability $`q`$ of a negative sign at each physical split, so its score at a branch is maximum for a negative sign and sum for a positive sign. Let $`N(t)`$ be the physical leaf count. The pure birth rates show that $`N(t)`$ is positive geometric of parameter $`e^{-t}`$, independently of all uniform-leaf choices and signs in the embedded permutation chain. Conditional on $`N(t)=k`$ the score is $`L_{k,1-q}`$. In particular
```math
 1\le Z_q(t)\le N(t),\qquad
 \mathbb E N(t)=e^t,\qquad \mathbb E N(t)^2=2e^{2t}-e^t .
```
The embedded scores are nondecreasing in the size at fixed $`q`$; replacing a point by two adjacent points allows any old increasing subsequence to keep one of the replacements.

Put $`m_q(t)=\mathbb E Z_q(t)`$, and $`Y_q(t)=Z_q(t)/m_q(t)`$. The first-split renewal formula differentiates under a first-moment bound on compact time intervals and gives
```math
 m_q'(t)=m_q(t)-q\,\mathbb E\min(Z_q(t),Z_q'(t)),\qquad
 (\log m_q)'(t)=1-q h_q(t),\quad h_q(t)=\mathbb E\min(Y_q(t),Y_q'(t)).
 \tag{1}
```
Here primes denote independent copies. Hence $`0\le h_q(t)\le1`$ and $`e^{(1-q)t}\le m_q(t)\le e^t`$. For $`qt\le C_0`$, this already bounds the second moment of $`Y_q(t)`$ by $`2e^{2C_0}`$, just by comparing with $`N(t)`$. One could instead use the stronger uniform geometric-horizon NBU bound, but it is not needed here.

For $`0\le s\le t`$, reveal the top Yule tree at physical time $`s`$. Its $`N(s)`$ leaf subtrees are fresh and independent through time $`t-s`$; pair their normalized actual scores $`Y_i`$ with their normalized actual counts $`G_i=e^{-(t-s)}N_i(t-s)`$ on the *same* subtree. The pairs are iid with both means one. When $`qt\le C_0`$, $`\mathbb E(Y_i-G_i)^2\le C_1(C_0)`$. Set $`A=e^{-s}`$ times the actual top-tree score on the $`Y_i`$'s and $`B=e^{-s}\sum_iY_i`$. Then
```math
 A\le B,\quad \mathbb E B=1,\qquad
 \rho:=\mathbb E A=e^{-s}\frac{m_q(t)}{m_q(t-s)}\in[e^{-qs},1].
```
Also $`A/\rho`$ is the normalized original score $`Y_q(t)`$ on this tree and $`e^{-s}\sum_iG_i=e^{-t}N(t)`$ is its own normalized count. Taking expectations along this coupling,
```math
 \begin{aligned}
 \mathbb E|Y_q(t)-e^{-t}N(t)|
 &\le \mathbb E|A/\rho-A|+\mathbb E|A-B|
   +\mathbb E|e^{-s}\textstyle\sum_i(Y_i-G_i)|\\
 &\le 2 q s+C_2(C_0)e^{-s/2}.
 \end{aligned}
 \tag{2}
```
For the last term, conditioning on the top count, all terms have mean zero; the second moment is $`e^{-2s}\mathbb E N(s)\mathbb E(Y_i-G_i)^2`$. This comparison is on a common physical tree, not merely a marginal comparison with an independent exponential.

A unit exponential $`E`$ has $`W_1`$-distance $`O(e^{-t})`$ from $`e^{-t}N(t)`$. For example $`N(t)=1+\lfloor E/[-\log(1-e^{-t})]\rfloor`$ in law; for $`t\ge\log2`$, the step size and the difference $`1-e^{-t}/[-\log(1-e^{-t})]`$ are $`O(e^{-t})`$. Since the minimum is Lipschitz in each of its two coordinates, (2) bounds $`|h_q(t)-1/2|`$ by $`C_3(C_0)(q s+e^{-s/2}+e^{-t})`$.

## 2. Integrate at critical times and de-Poissonize

For $`0<q<1/2`$, take $`s_0=2\log(1/q)`$. Throughout $`qt\le C_0`$ equation (1) and the preceding estimate, applied with $`s=s_0`$ from time $`s_0`$ onwards, imply
```math
 \left|\log m_q(t)-t+\tfrac q2t\right|
 \le C_4(C_0)\left(q\log(1/q)+q^2 t\log(1/q)\right).
 \tag{3}
```
Before $`s_0`$ use only $`0\le h_q\le1`$, including if the final time $`t`$ is smaller than $`s_0`$. If $`q=0`$ the mean is exactly $`e^t`$.

Now set $`t_n=\log n`$, $`q=q_n`$ and $`d=e^{-c/2}>0`$. Then (3) gives $`m_q(t_n)/n\to d`$. Taking $`s=\min(t_n,s_0)`$ in (2) yields $`\mathbb E|Y_q(t_n)-N(t_n)/n|\to0`$ because $`q\to0`$, $`q s\to0`$, and $`s\to\infty`$; at $`q=0`$ the scores and counts are identical. Combining the two estimates gives the same-tree relation
```math
 \mathbb E\left|\frac{Z_q(t_n)}n-d\frac{N(t_n)}n\right|\longrightarrow0,
 \qquad \frac{N(t_n)}n\Longrightarrow \operatorname{Exp}(1).
 \tag{4}
```
The argument also works at $`t_n=\log n+z`$ for any fixed real $`z`$, with the count limit $`e^z\operatorname{Exp}(1)`$. In the edge case $`c=0`$ there is a direct shortcut: $`0\le N(t)-Z_q(t)`$ and its mean divided by $`e^t`$ is at most $`1-e^{-qt}\le qt`$.

Fix $`\epsilon>0`$, choose $`0<\delta<1`$ with $`d\delta<\epsilon/2`$, and keep the single parameter $`q=q_n`$ in all embedded sizes in this argument. If the count $`k`$ at $`t_n`$ lies in $`[n,(1+\delta)n]`$, stochastic monotonicity in $`k`$ gives
```math
 \Pr\!\left(\frac{Z_q(t_n)-dN(t_n)}n>\frac\epsilon2\ \middle|\ N(t_n)=k\right)
 \ge \Pr(L_{n,1-q}/n>d+\epsilon).
```
Indeed $`d k/n\le d+\epsilon/2`$ and the conditional length has law $`L_{k,1-q}`$. If $`k\in[(1-\delta)n,n]`$, the analogous negative-deviation lower bound follows by $`L_{k,1-q}\le L_{n,1-q}`$ in the monotone coupling and $`dk/n\ge d-\epsilon/2`$. Both count events have limiting probability bounded away from zero by (4). This forces both deterministic-size deviation probabilities to vanish. Since the normalized lengths belong to $`[0,1]`$, convergence in probability implies all the stated mean-power conclusions.

If $`q_n\log n\to\infty`$, fix finite $`C>0`$. Eventually $`q_n\ge C/\log n`$, and couple on the same recursive tree with common uniforms for the signs. Replacing sums by maxima can only decrease the score, so this case is bounded above in stochastic order by the proven case $`q'_n=C/\log n`$, whose limit is $`e^{-C/2}`$. Let $`C`$ grow after $`n\to\infty`$. For the uniform form, any contrary choice of $`q_n`$ and a subsequence of sizes has a further subsequence along which $`q_n\log n`$ converges in the compactification $`[0,\infty]`$; apply the finite or infinite limit just proved.

## Sources and scope

[Féray–Rivera-Lopez, §1.1 and Proposition 4.2](https://arxiv.org/abs/2306.04278) give the model and recursive split representation. The [Gwynne–Féray project statement, printed p. 30 / PDF p. 32](https://bpb-us-w2.wpmucdn.com/voices.uchicago.edu/dist/f/2720/files/2025/07/FCC.AR_.2025.Final_.Compressed.pdf#page=32) seeks the fixed-bias recursive LIS exponent, not the finite-size triangular limit here. [Dubach, Propositions 2.1–2.2](https://arxiv.org/pdf/2307.05768#page=5) handles sampling from a fixed permuton and explicitly notes that mere permuton convergence of a sequence does not give that linear LIS limit. [Adhikari et al. Theorem 1.1 and §1.3](https://arxiv.org/pdf/2506.19123#page=8) concern a different Brownian model at fixed bias. Closest structural analogues are giant **root percolation clusters** in ordinary recursive or split trees, for example [Schweinsberg's theorem as restated by Bertoin](https://arxiv.org/pdf/1305.4762#page=3) and [Berzunza Ojeda–Cai–Holmgren, §1](https://alea.impa.br/articles/v19/19-26.pdf#page=7), in the regime of deletion probability $`c/\log n`$. Here a negative sign takes the maximum over two possible child continuations, not a fixed root-connected component after deleting a bond. The bounded primary-source search did not find the stated LIS limit. There is no centered fluctuation assertion in this note.
