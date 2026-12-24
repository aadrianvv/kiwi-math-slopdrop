# Rare positive signs at jointly growing sizes

This is a moving-bias result, distinct from the successive large-size-then-small-bias [stationary limit](RARE-POSITIVE.md). The proof uses the original recursive permutation model and scalar tail equations, not the fixed-bias exponent or stationary law.

**Theorem.** Let $`L_{n,p}`$ be the longest increasing subsequence length of a Féray–Rivera-Lopez recursive separable permutation with $`n`$ positions and direct-sum probability $`p`$. In the following limits $`p\downarrow0`$ and $`n=n(p)`$.

* If $`\log n/\log(1/p)\to b\in(0,\infty)\setminus\mathbb N`$, then
```math
 \Pr\big(L_{n,p}=2^{\lfloor b\rfloor}\big)\longrightarrow1.
```
If $`\log n/\log(1/p)\to0`$, the same conclusion holds with value one.
* For every fixed integer $`j\ge1`$ and $`n p^j\to\lambda\in(0,\infty)`$,
```math
 L_{n,p}\ \Longrightarrow\ 2^j-1+\operatorname{Bernoulli}(1-e^{-\lambda}).
```
This does not classify every logarithmically shifted subwindow around an integer $`b=j`$.

## 1. Marked-depth bound and tail equations

Run the rate-one binary Yule process started from one leaf, each branch independently positive with probability $`p`$. Its count $`N_t`$ is positive geometric of parameter $`e^{-t}`$, independently of the embedded uniform-leaf process; write $`X_p(t)`$ for its score. Conditional on $`N_t=n`$, this has law $`L_{n,p}`$. In the growing process the length is nondecreasing: replacing a point by two adjacent points retains an increasing subsequence by selecting one replacement whenever needed. Equivalently the weighted tree score combines the two children by sum for a positive branch and max for a negative branch.

Let $`D_p(t)`$ be the maximum number of positive signs along a root-to-leaf path. Induction on the tree gives $`X_p(t)\le 2^{D_p(t)}`$. The expected generating polynomial of leaf positive-depths is
```math
 \mathbb E\sum_{\ell\text{ live at }t} z^{d_\ell}
   =e^{(1-2p+2pz)t}.
```
Indeed a branch under a leaf of depth $`d_\ell`$ changes its contribution by $`z^{d_\ell}`$ in the negative case and by $`(2z-1)z^{d_\ell}`$ in the positive case. This gives the linear expectation differential equation for $`0\le z\le1`$, with initial value one, and identifies its nonnegative power-series coefficients. Consequently for each $`j\ge1`$,
```math
 \Pr(D_p(t)\ge j)\le e^t\Pr(\operatorname{Poisson}(2pt)\ge j)
                   \le e^t\frac{(2pt)^j}{j!}.
 \tag{1}
```
The last inequality is the factorial-moment bound.

For integers $`k\ge1`$ set
```math
 u_k(t)=\Pr(X_p(t)\ge k),\qquad \Xi_k(t)=\Pr(X_p(t)+X'_p(t)\ge k),
```
with independent $`X_p'(t)`$. Write $`a=1-2p`$, $`q=1-p`$, $`L=\log(1/p)`$. For $`k\ge2`$, conditioning on the first split and differentiating the resulting convolution for this bounded test gives
```math
 u_k'=a u_k-q u_k^2+p\Xi_k,\qquad u_k(0)=0.
 \tag{2}
```
Here $`u_1=1`$; the maximum has survival $`2u_k-u_k^2`$. Fix $`j\ge2`$, put $`U_j(t)=u_{2^j}(t)`$, and note
```math
 U_{j-1}(t)^2
 \le\Xi_{2^j}(t)
 \le U_{j-1}(t)^2+2u_{2^{j-1}+1}(t).
 \tag{3}
```
If two scores each do not exceed $`2^{j-1}`$ but their sum is at least $`2^j`$, both equal $`2^{j-1}`$; otherwise one exceeds that half. The final tail in (3) requires positive-depth at least $`j`$, and so obeys (1).

## 2. The upper atom at Yule critical times

Put $`g(s)=e^s/(1+e^s)`$. For each fixed $`j\ge1`$ we prove
```math
 U_j(t)\le\min(1,C_j p^j e^t)\quad(t\ge0,\ p\text{ sufficiently small}),
 \qquad
 U_j(jL+s)\longrightarrow g(s)\quad(s\in\mathbb R).
 \tag{4}
```
For $`j=1`$ all-zero-positive history is exactly the event $`X_p(t)=1`$, whose probability is $`1/(q+p e^t)`$ by averaging $`q^{N_t-1}`$ over the geometric law. Both claims follow.

Assume the $`j-1`$ claims. For $`0\le t\le jL+M`$, where $`M`$ is fixed, the integrals on the right of the linear upper comparison for (2) satisfy
```math
 \begin{aligned}
 \int_0^t e^{-a v}U_{j-1}(v)^2\,dv
 &\le \int_0^\infty e^{-a v}\min(1,C_{j-1}^2 p^{2(j-1)}e^{2v})\,dv
     =O_j(p^{a(j-1)})=O_j(p^{j-1}),\\
 \int_0^t e^{-a v}u_{2^{j-1}+1}(v)\,dv
 &\le\frac{(2p)^j}{j!}\int_0^t v^j e^{2p v}\,dv
     =O_{j,M}(p^j L^{j+1}).
 \end{aligned}
```
For the first line split at $`(j-1)L-\log C_{j-1}`$; the asymptotic $`p^{a(j-1)}\asymp p^{j-1}`$ uses $`pL\to0`$. Omitting the negative term in (2) and inserting these bounds and (3) gives the first part of (4) for $`t\le jL`$. With $`C_j\ge1`$ the estimate for $`t>jL`$ is simply $`U_j\le1`$.

For fixed $`s`$, the weighted forcing satisfies
```math
 p e^{a jL}\int_0^{jL+s}e^{-a v}\Xi_{2^j}(v)\,dv\longrightarrow1.
 \tag{5}
```
The error term in (3) contributes $`O_{j,s}(p L^{j+1})`$ by the second integral bound. For its main term substitute $`x=v-(j-1)L`$, giving prefactor $`p e^{aL}=e^{-2pL}\to1`$. The transformed integrand $`e^{-a x}U_{j-1}((j-1)L+x)^2`$ is bounded by $`C_{j-1}^2 e^{x}`$ for $`x\le0`$ and $`e^{-x/2}`$ for $`x\ge0`$ when $`p`$ is small. The integration interval expands to $`\mathbb R`$, and the induction limit gives $`\int_{\mathbb R}e^{-x}g(x)^2\,dx=1`$.

Let $`v_p(s)=U_j(jL+s)`$ for $`s\ge-jL`$, and extend by zero below. These are bounded and equicontinuous by (2). In the exact variation-of-constants equation,
```math
 e^{-as}v_p(s)+q\int_{-jL}^{s}e^{-a x}v_p(x)^2\,dx
  =p e^{a jL}\int_0^{jL+s} e^{-a v}\Xi_{2^j}(v)\,dv .
```
The first part of (4) already proved gives the same integrable bound at negative infinity for the nonlinear term. Every subsequential locally uniform limit $`v`$ therefore obeys
```math
 e^{-s}v(s)+\int_{-\infty}^s e^{-x}v(x)^2\,dx=1 .
```
In particular $`e^{-s}v(s)\to1`$ as $`s\to-\infty`$, and differentiating gives $`v'=v-v^2`$. This forces $`v=g`$, proving (4).

## 3. Collapse to the top two atoms

We show for each $`j\ge1`$ and fixed real $`s`$ that $`u_{2^j-1}(jL+s)\to1`$. The case $`j=1`$ is $`u_1=1`$. For $`j\ge2`$ put $`k=2^j-1`$ and $`t_0=(j-1)L`$. For any fixed $`R>0`$ the positive-depth bound gives
$`u_k(t)\le C_{j,R}p L^j`$ on $`[t_0-R,t_0]`$, since $`k>2^{j-1}`$. Also for every $`t`$,
```math
 \Xi_k(t)\ge U_{j-1}(t)\,u_{2^{j-1}-1}(t).
```
Integrate (2) between $`t_0-R`$ and $`t_0`$, ignoring the nonnegative initial term but keeping the negative quadratic as an error. Its magnitude over that interval is $`O_{j,R}(p^2 L^{2j})=o(p)`$. Thus by (4) and the induction hypothesis,
```math
 \liminf_{p\downarrow0}\frac{u_k(t_0)}p
 \ge \int_{-R}^{0} e^{-x}g(x)\,dx .
```
The right side tends to infinity as $`R\to\infty`$, so $`u_k(t_0)/p\to\infty`$. From $`t_0`$ onward, compare (2) from below with $`w'=aw-qw^2`$ started at $`u_k(t_0)`$; $`p\Xi_k\ge0`$ gives this scalar comparison. At elapsed time $`L+s`$, the explicit logistic solution tends to one, since $`e^{a(L+s)}u_k(t_0)\to\infty`$ and $`a/q\to1`$. This completes the induction. Finally $`u_{2^j+1}(jL+s)\to0`$ by (1) with depth $`j+1`$, since $`e^{jL+s}(2p(jL+s))^{j+1}=O_{j,s}(pL^{j+1})`$. Thus at Yule time $`jL+s`$ only the top two scores persist asymptotically, with top probability $`g(s)`$.

## 4. Deterministic sizes and noncritical powers

At $`t=jL+s`$, $`p^j N_t`$ converges to an exponential variable of rate $`e^{-s}`$. Conditional on $`N_t`$, the score has the deterministic-size recursive law, whose tails are nondecreasing in the size. Therefore the deterministic-size probabilities of a score below $`2^j-1`$ or above $`2^j`$ go to zero for $`np^j\to\lambda\in(0,\infty)`$: multiply the corresponding tail at $`n`$ by $`\Pr(N_t\le n)`$ or $`\Pr(N_t\ge n)`$, respectively, to bound it by the vanishing Yule tail. Both multipliers have positive limits.

For the top atom let $`f_p(x)=\Pr(L_{\max(1,\lfloor p^{-j}x\rfloor),p}\ge2^j)`$ on $`x>0`$. These functions are nondecreasing and bounded. From any sequence of $`p`$'s tending to zero choose a Helly subsequence converging at the continuity points of a nondecreasing $`f`$. A quantile coupling gives almost sure convergence of $`p^j N_t`$ to its continuous exponential limit at each fixed shift $`s`$. Evaluation of the functions at these moving arguments converges at continuity points of $`f`$ by squeezing between two fixed nearby arguments; the exponential avoids its countable discontinuity set. By bounded convergence and (4), with $`z=e^{-s}>0`$,
```math
 \int_0^\infty z e^{-zx} f(x)\,dx = g(s)=\frac1{1+z}.
```
This forces $`f(x)=1-e^{-x}`$: subtract the claimed function, use $`z=1,2,\ldots`$, substitute $`v=e^{-x}`$ to identify every polynomial moment of a bounded density on $`(0,1)`$ as zero, and use polynomial density in the continuous functions. Equality a.e. implies equality everywhere by monotonicity and continuity of $`1-e^{-x}`$. Every subsequence has this same limit; monotonicity again gives the value at $`x_p=np^j\to\lambda`$. This proves the critical deterministic-size claim.

If $`t/L\to b\in(j,j+1)`$ for $`j\ge0`$, (1) shows $`X_p(t)\le2^j`$ with probability tending to one. For $`j\ge1`$, nondecreasing scores and (4) at each $`jL+M`$ bound $`\liminf\Pr(X_p(t)\ge2^j)`$ below by $`g(M)`$; let $`M\to\infty`$. For $`j=0`$, the lower bound is automatic. At deterministic $`t=\log n`$, $`\Pr(N_t\le n)`$ and $`\Pr(N_t\ge n)`$ have positive limits as $`n\to\infty`$; the same comparison as above transfers both vanishing exceptional probabilities to $`L_{n,p}`$. If $`\log n/L\to0`$ one can also argue directly that $`\Pr(L_{n,p}>1)\le(n-1)p\to0`$, since at least one of the $`n-1`$ signs must be positive.

## Scope and provenance

The [Féray–Rivera-Lopez recursive separable model](https://arxiv.org/abs/2306.04278) is used in its exact uniform-position splitting version. Neither the Brownian separable model [Adhikari et al.](https://arxiv.org/abs/2506.19123) nor the iid real-valued stable-law LIS model is asserted to have these joint limits. The [Gwynne–Féray project statement, printed p. 30 / PDF p. 32](https://bpb-us-w2.wpmucdn.com/voices.uchicago.edu/dist/f/2720/files/2025/07/FCC.AR_.2025.Final_.Compressed.pdf#page=32) seeks an asymptotic exponent in the recursive model and does not state these joint limits. The endpoint asymptotics of the fixed-$`p`$ exponent are distinct from the moving-$`p`$ limit above. No claim of exhaustive priority screening is made.
