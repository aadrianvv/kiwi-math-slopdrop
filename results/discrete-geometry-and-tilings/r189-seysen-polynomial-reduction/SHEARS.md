# Polynomial conditioning for upper unitriangular matrices modulo integer shears

Supporting proof for [R189: Polynomial simultaneous reduction of a lattice and its dual](PROOF.md). The complete argument needs both this arithmetic lemma and the geometric flag construction there.

For $`F=\mathbb Z`$ or $`\mathbb R`$, let $`N_n(F)`$ denote the upper unitriangular matrices over $`F`$. Put

```math
 S'(W)=\max_{i,j}\{|W_{ij}|,|(W^{-1})_{ij}|\},\qquad
 \zeta(n)=\sup_{U\in N_n(\mathbb R)}
              \inf_{Z\in N_n(\mathbb Z)} S'(UZ).
```

This is precisely the unipotent conditioning parameter in [Bennett, Dadush and Stephens-Davidowitz, §2.6.2, immediately before Theorem 2.15](https://arxiv.org/pdf/1605.03613v3#page=11), where [Seysen's 1993 reduction](https://doi.org/10.1007/BF01202355), §3, is credited with $`\zeta(n)\le n^{O(\log n)}`$.

**Theorem.** For every $`n\ge1`$,

```math
 \boxed{\zeta(n)\le 2 (n+1)^5.}
```

In fact, for each input $`U`$ there is an explicit right multiplier $`Z\in N_n(\mathbb Z)`$ such that $`UZ`$ is the product of two unipotents whose deviations from the identity square to zero, with the indicated bound on the product and its inverse.

This is the upper unitriangular part of Seysen reduction. It does not by itself give polynomial Seysen condition numbers for arbitrary lattices: there is a separate Gram–Schmidt length problem, explained in §3. Sections 1–4 of the [main proof](PROOF.md) address the length problem; §5 combines the two parts.

## 1. Two interleaved square-zero factors

Use indices $`1,\ldots,n`$. Let $`M,R`$ be strictly upper triangular matrices supported on odd rows and even columns, and $`N,L`$ strictly upper triangular matrices supported on even rows and odd columns. Thus each squares to zero. Set

```math
 A=(I+L)M(I-L),\qquad B=(I+R)N(I-R),\qquad W=(I+A)(I+B).
 \tag{1}
```

Since $`A^2=B^2=0`$, we have $`W^{-1}=(I-B)(I-A)`$. We will choose the entries of $`M,N,L,R`$ in $`[0,1)`$ except for the first superdiagonal of $`M+N`$, which we choose in $`[1,2)`$. This will ensure $`U^{-1}W\in N_n(\mathbb Z)`$.

Write the offset of an entry $`(i,j)`$ as $`j-i`$. A product of strictly upper triangular matrices contributes to offset $`h`$ only through entries of positive offsets summing to $`h`$. Our four parameter matrices use only odd offsets. Expanding (1) through degree two gives

```math
 W=I+M+N+LM-ML+RN-NR+MN+
     \text{terms with at least three parameter factors}.
 \tag{2}
```

Use the condition that every strictly upper entry of $`U^{-1}W`$ is integral, proceeding by increasing offset $`1\le h<n`$. At offset $`h`$, $`(U^{-1}W)_{i,i+h}`$ equals $`W_{i,i+h}`$ plus a known expression involving only $`U^{-1}`$ and smaller offsets of $`W`$.

**Odd $`h`$.** Choose the entries of $`M+N`$ of offset $`h`$. In (2) the corresponding entry appears with coefficient one and all other terms at that position are known: a nonlinear term has at least three factors by parity, of offsets at most $`h-2`$. The entries of $`L+R`$ of offset $`h`$ do not occur yet. Thus one can make each entry integral by choosing the new parameter in $`[0,1)`$, or in $`[1,2)`$ for $`h=1`$. Write

```math
 p_i=(M+N)_{i,i+1}\quad (1\le i<n),
```

so $`1\le p_i<2`$.

**Even $`h`$.** We now choose the entries

```math
 z_i=(L+R)_{i,i+h-1}\quad(1\le i\le n-h+1).
```

All terms of offset $`h`$ with at least three parameter factors are already fixed, as is $`MN`$. In the four terms $`LM-ML+RN-NR`$, only pieces using offset $`h-1`$ of $`L+R`$ may be unknown. Thus

```math
 (U^{-1}W)_{i,i+h}=c_i+p_{i+h-1}z_i-p_i z_{i+1},
 \qquad 1\le i\le n-h,
 \tag{3}
```

where $`c_i`$ is known. Indeed for odd $`i`$ the positive term is from $`RN`$ and the negative from $`-ML`$; for even $`i`$ they are from $`LM`$ and $`-NR`$. This includes $`h=2`$.

Set $`z_1=0`$ and proceed from left to right, taking

```math
 z_{i+1}=\frac{\{c_i+p_{i+h-1}z_i\}}{p_i}
```

where braces denote fractional part in $`[0,1)`$. Each expression (3) becomes integral and each $`z_{i+1}`$ belongs to $`[0,1)`$ because $`p_i\ge1`$. In particular no bound depends on the length of the path. No earlier offset can be affected by these choices.

After offset $`n-1`$ set any unused entries to zero. This yields the required $`Z=U^{-1}W`$: it is integral, upper unitriangular and hence unimodular. For $`n=1`$ use $`W=Z=I`$.

## 2. Entry bounds

Factor the two products as

```math
\begin{aligned}
 W       &=(I+L)(I+M)(I-L)(I+R)(I+N)(I-R),\\
 W^{-1}  &=(I+R)(I-N)(I-R)(I+L)(I-M)(I-L).
\end{aligned}
```

Each off-diagonal parameter entry has magnitude at most one except that entries of $`M,N`$ at offset one may have magnitude up to two. A direct product estimate with bound two on both these factors gives $`4n^5`$, already polynomial. More precisely, in either product a nonzero term uses at most six strictly upper steps, and an entry $`(i,j)`$, $`i<j`$, receives at most

```math
 4\sum_{l=1}^{6}\binom{6}{l}\binom{j-i-1}{l-1}
 = 4\binom{j-i+5}{5}
```

in absolute value. This is at most $`2(n+1)^5`$: for $`n\ge2`$, $`\binom{j-i+5}{5}\le\binom{n+4}{5}\le (n+4)^5/120\le 32(n+1)^5/120`$. Diagonal entries are one. This proves the theorem. $`\square`$

## 3. Relation to the lattice problem

Suppose an arbitrary basis has QR form $`O D U`$ where $`O`$ has orthonormal columns, $`D=\operatorname{diag}(g_1,\ldots,g_n)`$ contains its positive Gram–Schmidt lengths and $`U\in N_n(\mathbb R)`$. Put $`\eta=\max_{i\le j}g_i/g_j`$. Applying the theorem gives another basis $`O D W`$ of the same lattice. For each $`i`$, the product of the length of its $`i`$-th column with the length of the corresponding dual column is at most

```math
 n S'(W)^2\cdot \max_{a\le i\le b}g_a/g_b
 \ \le\ 4n(n+1)^{10}\eta.
```

Indeed the primal column uses only rows $`\le i`$ of $`W`$ and the dual uses only indices $`\ge i`$ of row $`i`$ of $`W^{-1}`$, scaled reciprocally. This is the usual separation of the two parts in [Bennett, Dadush and Stephens-Davidowitz, Theorem 2.16](https://arxiv.org/pdf/1605.03613v3#page=11). The argument gives a polynomial result whenever $`\eta`$ is polynomial, but does not produce such a Gram–Schmidt flag in general. In particular the [general open question on their page 5](https://arxiv.org/pdf/1605.03613v3#page=5) is not claimed solved by this theorem alone.

The proof is an arithmetic construction, using fractional parts. We make no claim here about bit complexity. The accompanying [exact rational replay](checks/REPLAY.md) checks 135 inputs through dimension 16; the proof above is independent of computation.
