> **ID:** `Wave 53.3` · **Category:** Result on Externally Posed Problem
> **Field:** Algebra and coding · **Source Year:** 2026
> **Target / Source:** [MathOverflow 511647](https://mathoverflow.net/q/511647)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# 53.03 | The cyclotomic block matrix is a cyclic permutation on quadratics

**Exact source:** [MO 511647, taobaozhe, 2026](https://mathoverflow.net/questions/511647).
Both assertions in the question hold. In fact, for every integer $`n\ge2`$
for which the given block scheme is defined, $`A_n`$ is integrally similar
to the permutation of the degree-two monomials in $`n`$ variables induced
by an $`n`$-cycle. The characteristic polynomial is

```math
\chi_{A_n}(t)=
\begin{cases}
(t^n-1)^{(n+1)/2}, &n\text{ odd},\\
(t^n-1)^{n/2}(t^{n/2}-1), &n\text{ even}.
\end{cases}
```

Also $`A_n^n=I`$ for all these $`n`$. (The printed block scheme degenerates
at $`n=1`$; the natural one-variable continuation is $`[1]`$.)

Index the quadratic monomials $`X_aX_b`$, $`1\le a\le b\le n`$, by
increasing $`b`$, then increasing $`a`$. Encode a symmetric matrix $`M`$
by the coefficients of $`X^\top M X`$: $`x_{aa}=M_{aa}`$ and
$`x_{ab}=2M_{ab}`$ for $`a<b`$. Define the integer matrix $`B`$ by

```math
(By)_1=y_1+y_2,\qquad
(By)_i=y_{i+1}\quad(2\le i<n),\qquad
(By)_n=-\sum_{j=2}^n y_j.
```

We claim the questioned matrix sends the coefficients for $`M`$ to those
for $`BMB^\top`$. The first column block consists of the coordinates
$`(11,12,22)`$; every subsequent column block $`j`$ consists of all
$`(a,j+1)`$ with $`1\le a\le j+1`$. This is exactly the question's
partition of the columns.

Here is the output verification, with empty sums interpreted as zero.
For the outputs with $`b<n`$, the first output is
$`x'_{11}=x_{11}+x_{12}+x_{22}`$. For $`2\le b<n`$, one has
$`x'_{1b}=x_{1,b+1}+x_{2,b+1}`$ and $`x'_{ab}=x_{a+1,b+1}`$ for
$`2\le a\le b`$. These are the specified upper blocks. The bottom block
consists of the following:

```math
\begin{aligned}
x'_{1n} &=-x_{12}-2x_{22}-\sum_{b=3}^n(x_{1b}+x_{2b}),\\
x'_{an} &=-\sum_{i=2}^{a}x_{i,a+1}-2x_{a+1,a+1}
-\sum_{j=a+2}^n x_{a+1,j}\qquad (2\le a<n),\\
x'_{nn} &=\sum_{2\le a\le b\le n}x_{ab}.
\end{aligned}
```

The three displayed types are precisely the first lower row, the
intermediate lower rows, and the final lower row. The identification is
therefore entrywise, not an inference from numerical characteristic
polynomials.

To conjugate $`B`$, change coordinates by the cumulative sum
$`z_i=y_1+\cdots+y_i`$. Then $`By`$ corresponds to
$`(z_2,z_3,\ldots,z_n,z_1)`$. Equivalently, if $`S`$ is the cumulative-sum
matrix and $`P`$ the cyclic shift, $`SB=PS`$. Both $`S`$ and $`S^{-1}`$
are integer matrices. On the coefficient lattice of integer homogeneous
quadratics, the changes $`M\mapsto SMS^\top`$ and
$`M\mapsto S^{-1}M(S^{-1})^\top`$ are integer changes of basis: they are
ordinary substitutions by integer linear forms on the quadratic
polynomial. This exhibits an integral conjugacy from $`A_n`$ to the
coefficient action of $`M\mapsto PMP^\top`$. The latter is a permutation
of unordered index pairs, allowing a repeated index, and its $`n`$th
power is the identity.

The repeated-index pairs form one orbit of length $`n`$. For each
cyclic separation $`1\le d<n/2`$, the unordered distinct pairs at that
separation form one further orbit of length $`n`$; translating a pair
cannot fix it except by a swap, and a swap would force separation
$`n/2`$. If $`n`$ is even there is also one antipodal orbit of length
$`n/2`$. Since a length-$`\ell`$ permutation cycle contributes
$`t^\ell-1`$, this proves the formula. It also proves $`A_n`$ has exact
order $`n`$, since the repeated-index orbit has that order.

**Scope and prior work.** [Stelzer–Yong](https://arxiv.org/abs/2410.23009)
is the quoted RSK background; its Lemma 5.2 is a result for a different,
$`n`$-dimensional voting-weight matrix. This proof refers only to the
specific matrix stated in MO 511647. It neither requires nor asserts a
spectral theorem for all RSK weight spaces.
