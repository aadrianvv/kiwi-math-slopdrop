> **ID:** `Wave 48.5` · **Category:** Self-Posed Follow-Up
> **Field:** Algebra and coding · **Source Year:** —
> **Target / Source:** [Self-posed research target](https://mathoverflow.net/q/316836)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check-fourier-padic.py`](checks/check-fourier-padic.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Successive odd prime-power stabilization (Elkies 2018 baseline and 2026 valuation framework credited).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# The normalized Fourier permanent converges p-adically along prime powers

**Exact follow-up to [Zhi-Wei Sun, MathOverflow 316836 (2018)](https://mathoverflow.net/questions/316836/on-the-sum-sum-pi-in-s-ne2-pi-i-sum-k-1nk-pik-n).** Let $`S(n)`$ be the permanent of the unnormalised cyclic Fourier matrix, and take an odd prime $`p`$. Set $`A_k=S(p^k)/(p^k)!`$ for $`k\ge0`$. Then $`A_k\in 1+p\mathbb Z_p`$ and

```math
A_k\equiv A_{k-1}\pmod{p^k}\qquad(k\ge1).
```

In particular there is a $`p`$-adic unit $`A_\infty`$, and $`A_k\equiv A_\infty\pmod{p^{k+1}}`$. The first two digits are

```math
A_k\equiv
\begin{cases}
1+3 \pmod{9}, & p=3,\\
1 \pmod{p^2}, & p\ge5,
\end{cases}\qquad k\ge1.
```

This compares all successive prime-power levels, rather than only giving integrality, nonvanishing, exact valuations, or a prime-order congruence. Those earlier claims are not scored as new.

## Zero-sum partitions

Let $`n=p^k`$ and $`\zeta=e^{2\pi i/n}`$. Writing the permanent as $`\sum_\pi\prod_{x\in\mathbb Z/n}\zeta^{x\pi(x)}`$, expand the condition that all assigned $`\pi(x)`$ are distinct by Möbius inversion on set partitions of $`\mathbb Z/n`$. On each block $`B`$ of a partition, all chosen images are equal; summing over their common image gives $`n`$ if $`\sum_{x\in B}x=0\bmod n`$, and zero otherwise. The partition Möbius factor is $`\prod_B(-1)^{|B|-1}(|B|-1)!`$. Thus

```math
S(n)=\sum_{\mathcal P:\,\text{each block sums to }0}
(-1)^{n-r} n^r\prod_{B\in\mathcal P} (|B|-1)! ,
```

where $`r=|\mathcal P|`$. This is the known inclusion–exclusion expansion. Its one-block term is $`n!`$ (since $`n`$ is odd). For a list of positive block sizes $`b=(b_1,\ldots,b_r)`$ summing to $`n`$, put $`W_k(b)=n^r\prod_i(b_i-1)!/n!`$ and $`\Delta_k(b)=v_p(W_k(b))`$.

### Every block of a low-depth partition has a large p-power divisor

If a block of size $`c<n`$ is refined into two parts $`u,c-u`$, the valuation of its normalized weight increases by

```math
k-v_p\!\left(u\binom{c-1}{u}\right)\ge1.
```

Indeed $`v_p\binom{c-1}{u}`$ counts the carries when adding $`u`$ and $`c-1-u`$ in base $`p`$. There are at most $`k-1`$ possible carry positions and no carries in the first $`v_p(u)`$ digits because those digits of $`u`$ are zero. On the other hand, the depth of a two-block partition containing a block of size $`b_i`$ is exactly $`k-v_p(b_i)`$. To see this, $`\binom{n}{b_i}=(n/b_i)\binom{n-1}{b_i-1}`$, the last factor is a unit by Lucas, and $`v_p(n-b_i)=v_p(b_i)`$. Coarsen any given partition to this two-block partition and refine its complement, in $`r-2`$ splittings of proper blocks. Thus, for $`r\ge2`$,

```math
\Delta_k(b)\ge k-v_p(b_i)+r-2\qquad\text{for each }i .
```

In particular $`\Delta_k(b)\ge r-1`$, so $`A_k\equiv1\bmod p`$.

## Comparison of levels

Fix a precision $`D\ge1`$ and assume $`k\ge D`$. Work modulo $`p^D`$. Discard each *unordered* term of depth at least $`D`$ individually before passing to the ordered lists below. For a surviving size tuple with $`r\ge2`$ write $`\Delta=\Delta_k(b)<D`$ and put $`E=D-\Delta+v_p(r!)\ge1`$. The preceding bound gives

```math
v_p(b_i)\ \ge k-\Delta+r-2\ \ge E ,
```

because $`v_p(r!)\le r-2`$ for odd $`p`$ and $`r\ge2`$. The latter inequality follows from Legendre's formula for $`r\ge3`$ (the integer valuation is at most $`(r-1)/2\le r-2`$) and directly at $`r=2`$.

Let $`C_k(b)`$ count the **ordered** zero-sum partitions of $`\mathbb Z/p^k`$ with the prescribed size tuple. The subgroup of translations of order $`p^E`$ acts on these partitions because a generator changes the sum in block $`i`$ by $`b_ip^{k-E}`$, a multiple of $`p^k`$. Each partition not fixed by the subgroup of order $`p`$ has trivial stabilizer in the order-$`p^E`$ subgroup and hence belongs to an orbit of size $`p^E`$. Those fixed by order $`p`$ are unions of the $`p`$-cycles $`\{x+jp^{k-1}:0\le j<p\}`$; each cycle has sum $`px\bmod p^k`$ since $`p`$ is odd. Quotienting gives an exact bijection between the fixed ordered partitions and the ordered zero-sum partitions of $`\mathbb Z/p^{k-1}`$ of sizes $`b_i/p`$. Hence

```math
C_k(b)\equiv C_{k-1}(b/p)\pmod{p^E}.
```

The corresponding weights have the same depth and $`W_k(b)/W_{k-1}(b/p)\equiv1\bmod p^E`$: after taking out the multiples of $`p`$ in each factorial this ratio is exactly

```math
\frac{\prod_i\,\prod_{1\le j\le b_i,\ p\nmid j}j}
{\prod_{1\le j\le p^k,\ p\nmid j}j}.
```

All lengths are multiples of $`p^E`$, so the identical unit block products cancel modulo $`p^E`$. Multiplying weight and count, then dividing by $`r!`$ (each unordered partition has exactly $`r!`$ orderings when summed over all size tuples), still leaves congruence modulo $`p^{E+\Delta-v_p(r!)}=p^D`$. The sign $`(-1)^{n-r}`$ is unchanged, and the same depth identity holds on scaling *any* lower-level size tuple by $`p`$. Thus the surviving higher-level tuples correspond bijectively to the surviving lower-level tuples; the one-block term is $`1`$ at both levels. This proves $`A_k\equiv A_{k-1}\bmod p^D`$ for $`k\ge D`$. Taking $`D=k`$ proves the assertion and completeness of $`\mathbb Z_p`$ gives the limit and the stated rate.

## First two digits

By stabilization it is enough to take $`k=1`$. At depth one there are exactly two blocks; each split into sizes $`a,p-a`$ can be specified by its smaller block, $`1\le a\le(p-1)/2`$. Translation gives the same number of $`a`$-subsets in every sum residue, so the number of zero-sum smaller blocks is $`\binom pa/p\equiv(-1)^{a-1}/a\bmod p`$. The term has a minus sign. Wilson's theorem gives $`(a-1)!(p-a-1)!\equiv(-1)^{a+1}/a\bmod p`$ and $`(p-1)!\equiv-1\bmod p`$, so altogether

```math
A_1\equiv1+p\sum_{a=1}^{(p-1)/2}\frac1{a^2}\pmod{p^2}.
```

The half sum vanishes in $`\mathbb F_p`$ for $`p\ge5`$: it is half the sum over all nonzero residues, and inversion permutes those residues. At $`p=3`$ the half sum is $`1`$.

## Provenance and scope

[Elkies's MathOverflow answer](https://mathoverflow.net/questions/316836/on-the-sum-sum-pi-in-s-ne2-pi-i-sum-k-1nk-pik-n/316849) answers the original conjectures of integrality and divisibility at odd order and the prime-order congruence via translations. [Hugh Thomas (2004)](https://doi.org/10.1023/B:JACO.0000047292.01630.a6) and [Wang–Zhang (2026), proof of Theorem 1.3](https://arxiv.org/abs/2605.05117) give the partition expansion and the unique minimal-valuation contribution at prime-power orders, in the related determinant setting. The new part claimed here is the stronger valuation filter, comparison between consecutive levels modulo arbitrary precision, and the resulting normalized unit convergence. The MO original is already answered and not counted. No matching prior stabilization theorem located in targeted literature and registry searches.
