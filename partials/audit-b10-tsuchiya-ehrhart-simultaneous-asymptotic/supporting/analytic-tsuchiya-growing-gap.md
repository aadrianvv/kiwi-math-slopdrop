# A uniform cube-root-growing-gap window for Tsuchiya's Ehrhart bound

**Scope.** There are absolute constants $`c>0,d_0`$ such that the sharp bound in [Tsuchiya, arXiv:1501.02138, Conjecture 2.6](https://arxiv.org/pdf/1501.02138#page=10) holds whenever $`d\ge d_0`$, $`r=d-g\ge1`$, and $`3\le g\le c d^{1/3}`$ is odd. This is a uniform polynomially growing-gap extension of the earlier fixed-gap result. **It does not settle the interior range in the original conjecture.** Even gaps and $`g=3`$ were treated by Tsuchiya; his finite checks through $`d=1000`$ are also prior.

## 1. The exact coefficient target

Put $`P_d(x)=\prod_{i=1}^d(x+u_i)`$, where $`u_i=i-(d+1)/2`$. Write $`a_j=[t^r]\prod_{i=1}^d(t+i-j)`$ and $`N=\min_{2\le j\le \lceil d/2\rceil}a_j`$. The odd-gap symmetry is $`a_{d+1-j}=-a_j`$. By Hibi's prefix inequalities, each $`h^*`$-mass at index $`d+1-j`$ in the upper half can be paired to unused mass at index $`i\le j`$ in the lower half. Therefore it is sufficient that every lower-half singleton have coefficient at least $`N`$ and every inward pair satisfy $`a_j-a_i\le-2N`$ for $`i\le j`$. The unpaired sample $`a_1`$ is nonnegative, so to verify both conditions it is enough to find a negative allowed sample whose absolute value dominates all positive destinations of inward rises. Then $`d!g_r(P)\ge a_0+(d!\mathrm{vol}(P)-1)N`$, with sharp examples furnished by Tsuchiya's Lemma 1.1 at an index minimizing $`N`$.

Define $`s=\sqrt{(d+1)/12}`$ and the monic degree-$`g`$ polynomial

```math
Q_{d,g}(x)=\frac{[t^{d-g}]P_d(t+s x)}{\binom dg s^g}.
```

Thus the sample grid in $`x`$ has mesh $`1/s`$ and the samples $`a_j`$ are a common positive multiple of $`Q_{d,g}(((d+1)/2-j)/s)`$. The polynomial is odd in the present case and has real simple zeros by Rolle's theorem.

## 2. Uniform comparison in a Hermite basis

Use the probabilists' Hermite polynomials $`\mathrm{He}_n`$, whose generating series is $`e^{xz-z^2/2}`$. Put $`b_i=u_i/s`$, so $`\sum_i b_i^2=d(d-1)`$ and $`\max b_i^2\le3d`$. If $`G`$ has the gamma density $`v^de^{-v}/d!`$ on $`v>0`$, define

```math
F_d(z)=\mathbb E\prod_{i=1}^d(1+b_i z/G)
=\sum_{h=0}^d\frac{e_h(b)}{(d)_h}z^h.
```

The coefficient identity follows by integrating $`G^{-h}`$; $`(d)_h=d!/(d-h)!`$. Direct expansion of $`Q_{d,g}`$ now gives

```math
Q_{d,g}(x)=g![z^g]e^{xz}F_d(z).
```

There is an absolute $`C`$ such that for $`1\le g\le d^{1/3}`$ and large $`d`$,

```math
\sup_{|z|\le2\sqrt g}|e^{z^2/2}F_d(z)-1|\le Cg^2/d. \qquad (1)
```

To see this, pair the $`b_i`$'s with their negatives. On $`G\ge d/2`$, expand each $`\log(1-b_i^2z^2/G^2)`$; its argument lies within $`O(g/d)`$ of one. The sum of the remainders is $`O(g^2/d)`$ since $`\sum b_i^4\le 3d^3`$. Consequently the exponential after multiplication by $`e^{z^2/2}`$ has exponent $`V+O(g^2/d)`$, where

```math
V=\tfrac12 z^2\bigl(1-d(d-1)/G^2\bigr),\qquad \mathbb E V=0.
```

The last equality is exact. On $`G\ge d/2`$ we have $`|V|\le Cg(|G-d|+1)/d`$. The gamma moment formula gives $`\mathbb E(|G-d|+1)^4=O(d^2)`$ and
$`\mathbb E e^{a|G-d|}=O(1)`$ for $`a=O(g/d)`$: use the sum of the positive and negative moment-generating functions $`e^{-da}(1-a)^{-(d+1)}`$. Thus by Cauchy–Schwarz $`\mathbb E[|V|^2 e^{|V|};G\ge d/2]=O(g^2/d)`$. The truncated expectation of $`V`$ remains exponentially small, since both $`\Pr(G<d/2)`$ and $`d(d-1)\mathbb E[G^{-2};G<d/2]`$ are lower gamma tails with respective shapes $`d+1,d-1`$. This handles the Taylor remainder and linear term on $`G\ge d/2`$.

Finally put $`B=\max_i|b_i z|=O(\sqrt{dg})=o(d)`$. On the discarded range the absolute expected product is at most

```math
\frac1{d!}\int_0^{d/2}(v+B)^d e^{-v}\,dv
\le e^B\Pr(G\le d/2+B),
```

which is exponentially small, even multiplied by $`e^{|z|^2/2}`$. A fixed exponential Markov bound suffices once $`d/2+B\le5d/8`$. This proves (1).

Let $`\psi_m(x)=e^{-x^2/4}\mathrm{He}_m(x)/((2\pi)^{1/4}\sqrt{m!})`$, the $`L^2(\mathbb R)`$-normalized Hermite function. Then

```math
\|\psi_m\|_\infty=O((m+1)^{1/4}),\qquad \|\psi'_m\|_\infty=O((m+1)^{3/4}). \qquad (2)
```

For the first inequality use $`\|\psi_m\|_\infty^2\le2\|\psi_m\|_2\|\psi_m'\|_2`$ and the norm of the derivative from the usual ladder formula. The derivative bound follows from the same ladder formula using the first bound termwise. If $`c_h=[z^h]e^{z^2/2}F_d(z)`$, then $`c_0=1`$ and Cauchy's inequality gives $`|c_h|\le C(g^2/d)(2\sqrt g)^{-h}`$ for $`h\ge1`$. The exact Hermite expansion $`Q_{d,g}=\sum_h(g)_h c_h\mathrm{He}_{g-h}`$, combined with $`\sqrt{(g)_h}\le g^{h/2}`$, gives from (2)

```math
\sup_{x\in\mathbb R}\left|
\frac{e^{-x^2/4}}{(2\pi)^{1/4}\sqrt{g!}}
\bigl(Q_{d,g}(x)-\mathrm{He}_g(x)\bigr)\right|
\le Cg^{9/4}/d. \qquad (3)
```

## 3. Uniform control of the outer Hermite lobe

To avoid any asymptotic special-function input, write $`q(x)=g+\tfrac12-x^2/4`$, so $`\psi_g''+q\psi_g=0`$. On the positive axis where $`q>0`$, the energy $`S=\psi_g'^2+q\psi_g^2`$ has $`S'=q'\psi_g^2\ge(q'/q)S`$. Also $`S(0)\gg \sqrt g`$ by the exact Hermite values at zero for even degree and the derivative identity for odd degree, using the elementary central binomial estimate. At any critical point $`c`$ of $`\mathrm{He}_g`$, $`\psi_g'(c)=-c\psi_g(c)/2`$, so $`S(c)=(g+\tfrac12)\psi_g(c)^2`$. The Hermite Jacobi matrix, with positive edges $`\sqrt i`$ for $`i=1,\ldots,g-2`$, gives $`|c|\le 2\sqrt{g-2}`$ for the roots of $`\mathrm{He}_{g-1}`$, by the row-sum bound. Hence $`q(c)\ge 5/2`$. Integrating the energy inequality and using parity yields

```math
|\psi_g(c)|\gg g^{-3/4}
\quad\text{at every zero \(c\) of \(\mathrm{He}_g'\)}. \qquad (4)
```

Let $`z_1>z_2`$ be the largest two zeros of $`\mathrm{He}_g`$, $`c_g`$ the largest critical point, and $`x_*=(z_1+z_2)/2`$. For all sufficiently large $`g`$,

```math
z_2\ge2\sqrt g-O(g^{-1/6}),\qquad
z_1-z_2\gg g^{-1/6},\qquad z_1-c_g=O(g^{-1/2}). \qquad (5)
```

For the first claim, take two nonadjacent blocks of $`\lfloor g^{1/3}\rfloor`$ vertices in the last $`2\lfloor g^{1/3}\rfloor+1`$ vertices of the Jacobi matrix of $`\mathrm{He}_g`$, leaving one vertex between them. The discrete sine trial vector in each block has Rayleigh quotient at least $`2\sqrt{g-2m-1}\cos(\pi/(m+1))`$ for $`m=\lfloor g^{1/3}\rfloor`$; the trial vectors do not interact. The min–max principle proves the claim. In $`[z_2,z_1]`$, this implies $`q(x)\le Cg^{1/3}`$. Integration by parts in the Hermite function ODE and the Dirichlet Poincaré inequality give $`(\pi/(z_1-z_2))^2\le Cg^{1/3}`$. Finally the logarithmic derivative at $`c_g`$ gives $`1/(z_1-c_g)=\sum_{z_j\ne z_1}(c_g-z_j)^{-1}\gg\sqrt g`$, since all roots are in $`[-2\sqrt g,2\sqrt g]`$. This proves (5).

In particular $`z_2<x_*<c_g<z_1`$ and $`c_g-x_*\gg g^{-1/6}`$. On $`(z_2,z_1)`$, the function $`-\psi_g`$ is positive and concave, since $`q>0`$ there. Thus $`-\psi_g(x_*)\ge \frac12(-\psi_g(c_g))\gg g^{-3/4}`$.

## 4. Sign and amplitude on the Ehrhart grid

Choose an absolute $`c>0`$ small enough that for $`g\le c d^{1/3}`$, the bound in (3) is smaller than half the lower bounds just established at all Hermite extrema and at $`x_*`$. The signs of $`Q_{d,g}`$ therefore alternate correctly at the $`g-1`$ Hermite critical points, with the largest of them replaced by the negative point $`x_*`$. This replacement is still strictly to the right of the preceding (positive) critical point, which lies below $`z_2`$. Together with the signs at infinity, this yields exactly one $`Q_{d,g}`$-root in each interval; in particular $`x_*`$ lies in its outer negative lobe, strictly beyond its second-largest root. Hence a positive destination of an inward rise has $`x\le x_*`$: positive samples beyond the outermost root are on the monotone increasing tail, and between $`x_*`$ and that root the polynomial is negative.

Take $`x_0`$ the nearest allowed grid point to $`c_g`$. Its distance is $`O(d^{-1/2})`$; (5) puts this point in the grid range for all large $`d`$. By (2) and (4), the weighted Hermite amplitude there is still negative and has magnitude $`\gg g^{-3/4}`$, since $`g^{3/4}d^{-1/2}\le c^{3/2}g^{-3/4}`$; reduce $`c`$ further if necessary. By (3), the same is true for the weighted $`Q_{d,g}`$ amplitude. In contrast, any positive destination lies in $`[0,x_*]`$, where by (2)–(3) its unweighted value is bounded by $`C\sqrt{g!}g^{1/4}e^{x_*^2/4}`$. The negative sample has unweighted magnitude at least $`c'\sqrt{g!}g^{-3/4}e^{x_0^2/4}`$. Their ratio is at least

```math
c'' g^{-1}e^{(x_0^2-x_*^2)/4}\ \ge\ c'' g^{-1} e^{c''' g^{1/3}}>1
```

for all sufficiently large $`g`$, using (5). The bounded number of smaller odd gaps are handled by the known fixed-gap comparison: convergence to Hermite on compact sets, and strict increase on the positive axis of $`\mathrm{He}_g^2+(\mathrm{He}_g')^2/g`$ between extrema, give strict dominance of the outer negative extremum, which persists on a shrinking grid. Increase $`d_0`$ to cover those gaps. The pairing criterion in section 1 proves the asserted sharp bound.

**Remaining gap.** The proof relies on a Hermite approximation whose error is small only in a near-top-degree window; it provides no uniform bound through $`g`$ comparable to $`d`$. It also does not produce a counterexample. An exact-source/title and indexed-public-repository search located Tsuchiya's stated special cases and finite verification but no matching uniform cube-root growing-gap result; this is only a bounded novelty check.
