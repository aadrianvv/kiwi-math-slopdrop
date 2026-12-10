# A witness beyond the low-type and recent Apéry criteria

The earlier witness in this folder excludes several named criteria, but residue replay finds type 4 on the checked fixtures, so it should not be used to distinguish the new theorem from the classical type bound. The following infinite family has an exact Apéry description that certifies high type instead.

Let $`K\ge400`$, $`N=3K+3`$, $`m=3N`$, and $`M>3N`$ be an integer. Choose $`A\subseteq\{1,\ldots,N-1\}`$ of size $`K`$, containing $`1,N-1`$, so that every element of $`\{1,\ldots,N-1\}\setminus A`$ is the integer sum of two elements of $`A`$. One explicit choice starts with

```math
[1,L]\ \cup\ \{L,2L,\ldots,\lfloor(N-1)/L\rfloor L\}\ \cup\ \{N-1\},
\qquad L=\lceil\sqrt N\rceil,
```

and adds the smallest unused integers until there are $`K`$ of them. The initial set has at most $`2\lceil\sqrt N\rceil+1<K`$; division with remainder by $`L`$ gives the sum property.

Use the semigroup

```math
S=\left\langle m,\ 4N,\ Mm+r+jN:\ r\in A,\ j=0,1,2\right\rangle .
```

It is numerical since the gcd of $`m,4N,Mm+1`$ is one. The two small generators are minimal. Each high generator has its own residue modulo $`m`$; positive additions from the small generators are at least $`m`$, larger than the spread of high generators, and two high generators exceed every generator. A high generator is not a sum of only small generators because its residue modulo $`N`$ is nonzero. Thus $`e=3K+2=N-1`$, $`m/4\le e<m/3`$, and $`m\ge12\cdot4^4`$. The order of $`4N`$ modulo $`m`$ is 3.

**Exact Apéry elements.** The three classes in residue 0 modulo $`N`$ are represented by $`0,4N,8N`$. For $`r\in A`$, those at residues $`r+jN\bmod m`$ are precisely $`Mm+r+jN`$. One verifies minimality because no element below $`Mm`$ can leave the zero coset modulo $`N`$, and each listed value is in the first interval of length $`m`$ at or above $`Mm`$. For $`r\notin A`$, $`1\le r\le N-1`$, at least two high summands are needed. Write $`r=a+b`$ with $`a,b\in A`$ (ordinary integer sum with no wrap). Then $`2Mm+r+jN`$ is the sum of two high generators with shifts $`0,jN`$. This is the first integer in its residue class above $`2Mm`$, and therefore its Apéry element.

Every one of the $`3(N-1-K)`$ two-generator Apéry representatives is maximal in the Apéry order: adding any positive semigroup element, of value at least $`m`$, exceeds the entire Apéry set, whose maximum is less than $`(2M+1)m`$. Consequently the type is at least $`3(N-1-K)=6K+6>e`$. If $`R`$ is the largest omitted $`r`$ in $`[1,N-1]`$, then $`W=2Mm+R+2N`$ and $`c=W-m+1=2Mm+R-N+1`$. Since $`N-1\in A`$, $`c`$ is not divisible by $`m`$. The first three positive Apéry quotients are $`1,2,M`$ and the first Kunz layer has only one nonzero entry.

**Scope checks.** This family is not covered by the order hypothesis of [Chatterjee–Mandal–Mohan Theorem 1.3](https://arxiv.org/html/2612.02495v1), by their exact low-quotient test (Theorem 1.4 requires $`Y\ge M+9`$), or by their derived arbitrary-element and generator tests (Corollaries 1.10 and 1.12). For Corollary 1.10, any permissible element has order at least 4 and therefore is outside the subgroup of order 3, making its quotient at least $`M`$; for 1.12, $`a_4`$ has quotient $`M`$. In all three tests the resulting required binomial count exceeds $`m-e`$ since $`M>m`$. It also fails the first-layer tests quoted in their Remark 1.13, the small-prime exclusion of [Moscariello–Sammartano](https://arxiv.org/abs/1408.5331), the unconditional one-third and conductor-aligned one-quarter bounds of [Eliahou](https://hal.science/hal-04234167v4), and the [classical criterion type $`\le e-1`$](https://arxiv.org/abs/2608.12531). This is a witness beyond those named sufficient conditions, not a claim that no other test can settle a specific semigroup.
