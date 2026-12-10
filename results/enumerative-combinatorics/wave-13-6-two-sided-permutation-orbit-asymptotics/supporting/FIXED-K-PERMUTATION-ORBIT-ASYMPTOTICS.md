# The sharp fixed-k orbit rate and its full expansion

For Bouthat–Tripathi's [Problem 3](https://arxiv.org/html/2508.07463v1#S5) (2025), the answer for each fixed integer $`k\ge3`$ is

```math
R(n,k)\sim 2^{k-2}n^{-2(k-2)}.
```

More precisely, put $`d=k-2`$. At every order $`L\ge2d`$,

```math
R(n,k)=\sum_{s=2}^{\lfloor L/d\rfloor}
\frac{\sum_{\mu\vdash s:\,m_1(\mu)=0}z_\mu^{d}}
{((n)_s)^d}+o(n^{-L}).
```

Expanding the displayed descending-factorial denominators gives the all-orders power series asked in Problem 4 under the intended fixed-k reading. As printed Problem 4 says fixed n while expanding in 1/n; no literal fixed-n limit is claimed.

## Burnside separation

Set $`N=n!`$. A pair of permutations acts on $`S_n`$ by $`x\mapsto gxh^{-1}`$. For each pair of types $`\alpha,\beta`$, the number of fixed k-sets of type $`\lambda\vdash k`$ in the induced action is a product over orbit sizes $`j`$ of binomial coefficients choosing $`m_j(\lambda)`$ cycles of size $`j`$. There are $`N/z_\alpha`$ and $`N/z_\beta`$ permutations of the respective types. Thus their contribution to the relative error, excluding the identity pair, is that product times $`1/(z_\alpha z_\beta\Lambda_n(k))`$, where $`\Lambda_n(k)=\binom Nk/N^2`$. This is Bouthat–Tripathi's equation (4.1).

Let $`a=m_1(\lambda)`$, $`b=\sum_{j\ge2}m_j(\lambda)`$. For $`\lambda\ne1^k`$ we claim a superpolynomially small contribution. Use at most $`N`$ cycles of each size and $`1/\Lambda_n(k)=O_k(N^{2-k})`$. When $`a\ge1`$, only $`\alpha=\beta`$ contributes because the fixed-point equation conjugates $`h`$ to $`g`$; the number of fixed points is $`z_\alpha`$. For $`a\ge2`$ the resulting bound is

```math
O_k(N^{2-k+b})\sum_\alpha z_\alpha^{a-2}
\le O_k(p(n)N^{a+b-k})=O_k(p(n)/N),
```

since $`a+2b\le k`$ and $`b\ge1`$. For $`a=1,k\ge4`$, the sum of $`z_\alpha^{-1}`$ is 1 and $`2-k+b\le-1`$. For $`a=0,k\ge5`$, the sum over type pairs of $`1/(z_\alpha z_\beta)`$ is 1 and $`2-k+b\le-1`$.

The leftover cases are $`(k,\lambda)=(3,(2,1)),(3,(3)),(4,(2,2))`$. The prime-cycle estimates in Bouthat–Tripathi Proposition 4.2 bound them respectively by constants times $`p(n)2^{-(n-1)/2}`$, $`p(n)^2 3^{-(n-1)/3}`$, and $`p(n)^2 2^{-(n-1)}`$. These estimates also follow directly by applying their Lemma 3.2 at prime 2 or 3 before summing types. Since $`p(n)=e^{O(\sqrt n)}`$, all omitted terms are $`o(n^{-M})`$ for every fixed $`M`$.

## The centralizer moment and its tail

The remaining $`\lambda=1^k`$ term is

```math
\frac{N^2}{(N)_k}\sum_{\alpha\ne1^n}\frac{(z_\alpha)_k}{z_\alpha^2}
=\sum_{\alpha\ne1^n}(z_\alpha/N)^d+O_k(p(n)/N).
```

Indeed $`(z)_k=z^k+O_k(z^{k-1})`$ uniformly for positive integral $`z`$; apply $`z\le N`$ to the divided error and to the relative falling-factorial correction at $`N`$.

For a type $`\alpha=1^{n-s}\mu`$ with no ones in $`\mu`$, $`z_\alpha/N=z_\mu/(n)_s`$. Theorem 3 and equation (2.59) of [Ben Geloun–Ramgoolam, 2022](https://doi.org/10.1088/1751-8121/ac9b3b) give for each fixed $`J\ge2`$

```math
\sum_{\alpha:\,n-m_1(\alpha)>J}z_\alpha/N=o(n^{-J}).
```

Because all these summands are nonnegative, the tail of their $`d`$-th powers is bounded by the $`d`$-th power of their sum, hence is $`o(n^{-dJ})`$. For $`J=\lfloor L/d\rfloor`$ use the bound with $`J+1`$, and separately drop the finite support-$`J+1`$ term $`O(n^{-d(J+1)})`$. This proves the claimed all-order expansion including its little-oh error. The unique support-two type is one transposition, with $`z_\mu=2`$, giving the sharp constant.

The coefficient of $`n^{-j}`$ is a sum over $`2\le s\le j/d`$ and fixed-point-free types $`\mu\vdash s`$ of $`z_\mu^d`$ times the coefficient of $`t^{j-ds}`$ in $`\prod_{a=1}^{s-1}(1-at)^{-d}`$. In particular all coefficients count explicit finite objects: $`d`$ independent centralizer elements of a representative of type $`\mu`$, and $`d`$ ordered words over an $`a`$-letter alphabet for each $`1\le a<s`$, with total word length $`j-ds`$.

## Prior scope

The unweighted power-one moment expansion is already Ben Geloun–Ramgoolam's rank-three theorem. The same positive-tail argument proves the fixed higher-rank asymptotic series for the ordinary rank-d tensor count in their §4, not the nested nonperturbative conjecture. The additional step for the orbit problem is to show that all nontrivial subset-cycle contributions vanish faster than every power. Bouthat–Tripathi gave the uniform quadratic rate but explicitly asked for the sharp fixed-k rate. Searches by title, arXiv identifier, authors and transposition/centralizer formulation, including public GitHub/Lean and agent-assisted archives, found no matching orbit theorem. Candidate novelty, not certified.
