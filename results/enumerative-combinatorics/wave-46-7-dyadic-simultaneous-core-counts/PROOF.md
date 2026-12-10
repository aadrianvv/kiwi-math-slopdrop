> **ID:** `Wave 46.7` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2021
> **Target / Source:** [MathOverflow 402670](https://mathoverflow.net/q/402670)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Left to Solve PR #215173 (Dec 7, 2026) for all-s clipped-room recursion formula; retained scope is the sharp logarithmic asymptotic and single-core extensions.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# Exact enumeration and growth of binary simultaneous cores

**Algorithmic answer to [T. Amdeberhan, MathOverflow 402670](https://mathoverflow.net/questions/402670/enumerating-multi-core-binary-partitions?r=31) (2021).** A binary partition has all its part sizes powers of two. This gives an explicit clipped-multiplicity sum for the number $`f_s`$ of $`(s,s+1)`$-core binary partitions, including the empty partition. It does not need to generate Young diagrams or test hooks one at a time. In addition

```math
\ln f_s=\frac{(\ln s)^2}{\ln 2}
+O(\ln s\,\ln\ln s).
```

The same leading logarithmic asymptotic holds for binary $`s`$-cores alone. An elementary closed form with no recurrence is not asserted.

## All hooks of a block form intervals

Write the distinct part sizes in increasing order as $`0=L_0<L_1<\cdots<L_d`$, with corresponding positive multiplicities $`m_j`$. In a row of length $`L_j`$ consider columns $`c`$ with $`L_{i-1}<c\le L_i`$, $`1\le i\le j`$. Rows from groups $`i`$ to $`j-1`$ are all below that row and have a cell in column $`c`$; shorter groups have no such cell. Choose the row within its group by the number $`r`$ of same-length rows below it, where $`0\le r<m_j`$. The hook at column $`c`$ has length

```math
L_j-c+1+r+\sum_{h=i}^{j-1}m_h.
```

Varying $`c`$ and $`r`$ independently shows that the set of hook lengths in these row/column blocks is *every* integer of the interval

```math
\left[L_j-L_i+1+\sum_{h=i}^{j-1}m_h,\quad
L_j-L_{i-1}-1+\sum_{h=i}^{j}m_h\right].
```

The interval formula includes the last-cell hooks $`1,\dots,m_j`$.

## Exact clipped-multiplicity formula

For a fixed prefix $`L_1,\dots,L_{j-1}`$ and $`m_1,\dots,m_{j-1}`$ satisfying the core condition, take the next part size $`L_j`$. For $`1\le i\le j`$ let $`S_{ij}=\sum_{h=i}^{j-1}m_h`$ and $`\ell_{ij}=L_j-L_i+1+S_{ij}`$. If $`\ell_{ij}\le s+1`$, let $`b_{ij}`$ be the least member of $`\{s,s+1\}`$ at least $`\ell_{ij}`$. The allowed positive multiplicities for $`L_j`$ are exactly the consecutive integers from 1 through

```math
c_j=\min_{i:\ \ell_{ij}\le s+1}\bigl(b_{ij}-L_j+L_{i-1}-S_{ij}\bigr).
```

An empty range contributes zero. The test is precisely that the right endpoint of each interval with a candidate forbidden hook lies strictly below it. Adding rows above a fixed prefix does not change any hook in the prefix, so the conditions imposed here are necessary and sufficient, independent of later choices.

The term $`i=j`$ gives $`m_j\le s-(L_j-L_{j-1})`$. Thus distinct consecutive sizes differ by at most $`s-1`$ and all $`m_j\le s-1`$. Because the sizes are dyadic, the preceding distinct size is at most $`L_j/2`$ (and zero works in the first step), so $`L_j\le 2(s-1)`$. The exact count is one for the empty partition plus, for every nonempty increasing sublist of dyadic powers at most $`2(s-1)`$, the nested sum of $`1`$ over each $`1\le m_j\le c_j`$. For a single forbidden length $`s`$ use the same formula with $`b_{ij}=s`$ and test only $`\ell_{ij}\le s`$. This is an $`s^{O(\log s)}`$ arithmetic algorithm by exploring all multiplicity choices on the $`O(\log s)`$ powers, with constant-work hook inequalities per row block after suffix sums.

The included replay gives, for $`s=11,\dots,20`$,

```math
543,\ 772,\ 1233,\ 1886,\ 2821,\ 4119,\ 7931,\ 12310,\ 17380,\ 23281 .
```

In particular the thread activity's 1222 at $`s=13`$ undercounts by eleven; the public Lean statement already records the correct value 1233, and priority for that numerical correction is not claimed.

## Logarithmic growth with the leading constant

For either kind of core the upper estimate is $`s^J`$ where $`J`$ is the number of dyadic powers at most $`2(s-1)`$: each multiplicity, including zero, is one of at most $`s`$ choices. Here $`J=(\ln s)/(\ln 2)+O(1)`$. For the lower estimate use only dyadic parts at most $`s/2`$, of which there are $`J'=(\ln s)/(\ln 2)+O(1)`$, each with multiplicity in $`\{0,\dots,\lfloor s/(2J')\rfloor\}`$. Every resulting partition has at most $`s/2`$ rows and length at most $`s/2`$ in its longest row, so its largest hook is at most $`s-1`$. All these choices count for both kinds of core. Taking logs gives the stated two-sided estimate.

## Prior and scope

The author's thread and Richard Stanley credit the multiplicity/consecutive-gap observations; those are not novel. [Anderson's core-partition theory](https://doi.org/10.1016/S0012-365X(01)00343-0) concerns unrestricted simultaneous cores and does not directly impose dyadic part sizes. The [Left to Solve record](https://lefttosolve.com/p/mo-402670) already records the numeral 1233 in its formal target and reports a proof submission, but no accepted proof was shown in the checked record; its displayed signature does not state the logarithmic growth law or identify the implementation of its function named total. No matching closed block-cap recurrence and asymptotic was located in the original discussion, previous waves, or indexed literature and public proof sources. The all-parameter recurrence and leading logarithmic growth, rather than a list of first terms, are the claims for this entry.
