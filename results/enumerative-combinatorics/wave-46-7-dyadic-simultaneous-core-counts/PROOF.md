> **ID:** `Wave 46.7` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2021
> **Target / Source:** [MathOverflow 402670](https://mathoverflow.net/q/402670)
> **Verification Status:** ⚙️ Pure proof; sanity check bundled · Lean 4 not started
> **Scope & Prior-Work Credit:** The all-s clipped recursion for the number of binary (s,s+1)-cores, with the value 1233 at s = 13, is the formal target of the open-math-agents / Left to Solve problem `mo-402670` (statement committed 29 Nov 2026) and was proved in Lean there (PR #215173, 6–7 Dec 2026); this file gives a paper proof of the same recursion. Only here: the leading-order growth ln f_s = (ln s)²/ln 2 + O(ln s ln ln s), and the same recursion and growth for binary s-cores.
> **Independent overlapping work.** This result was also obtained independently by the Left to Solve project ([Lean record mo-402670](https://lefttosolve.com/p/mo-402670)). The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED (the exact recursion is also the formal target of a public Lean problem, see Prior work) — [report](../../../review/reports/wave-46-7.md)

---

# Exact enumeration and growth of binary simultaneous cores

**Algorithmic answer to [T. Amdeberhan, MathOverflow 402670](https://mathoverflow.net/questions/402670/enumerating-multi-core-binary-partitions?r=31) (2021).** A binary partition has all its part sizes powers of two. This gives an explicit clipped-multiplicity sum for the number $`f_s`$ of $`(s,s+1)`$-core binary partitions, including the empty partition. It does not need to generate Young diagrams or test hooks one at a time. In addition

```math
\ln f_s=\frac{(\ln s)^2}{\ln 2}
+O(\ln s\,\ln\ln s).
```

The same leading logarithmic asymptotic holds for binary $`s`$-cores alone. An elementary closed form with no recurrence is not asserted.

**Statement.** For $`s\ge1`$ let $`f_s`$ be the number of partitions (the empty one included) all of whose parts are powers of two and none of whose hook lengths equals $`s`$ or $`s+1`$, and $`c_s`$ the number of such partitions with no hook length $`s`$. (i) $`f_s`$ and $`c_s`$ equal the clipped-multiplicity sums of the next two sections, for every $`s`$. (ii) $`\ln f_s=(\ln s)^2/\ln 2+O(\ln s\ln\ln s)`$ and $`\ln c_s=(\ln s)^2/\ln 2+O(\ln s\ln\ln s)`$ as $`s\to\infty`$. The source question (Amdeberhan, MO 402670, Aug 2021) asks for "the total number $`f_{s,s+1}`$ of $`(s,s+1)`$-core binary partitions", with $`f_{1,2}=1,\dots,f_{5,6}=19`$ (empty partition included); Stanley's comment there asks the same for $`s`$-cores. (i) is an algorithmic answer, not a closed form.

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

The replay [`checks/check_binary_cores.py`](checks/check_binary_cores.py) (added by the verification campaign; brute force over hook sets and the clipped formula agree) gives, for $`s=11,\dots,20`$,

```math
543,\ 772,\ 1233,\ 1886,\ 2821,\ 4119,\ 7931,\ 12310,\ 17380,\ 23281 .
```

In particular the thread activity's 1222 at $`s=13`$ undercounts by eleven; the public Lean statement already records the correct value 1233, and priority for that numerical correction is not claimed.

## Logarithmic growth with the leading constant

For either kind of core the upper estimate is $`s^J`$ where $`J`$ is the number of dyadic powers at most $`2(s-1)`$: each multiplicity, including zero, is one of at most $`s`$ choices. Here $`J=(\ln s)/(\ln 2)+O(1)`$. For the lower estimate use only dyadic parts at most $`s/2`$, of which there are $`J'=(\ln s)/(\ln 2)+O(1)`$, each with multiplicity in $`\{0,\dots,\lfloor s/(2J')\rfloor\}`$. Every resulting partition has at most $`s/2`$ rows and length at most $`s/2`$ in its longest row, so its largest hook is at most $`s-1`$. All these choices count for both kinds of core. Taking logs gives the stated two-sided estimate.

## Prior work and what is new

*Verification campaign.* The Left to Solve / open-math-agents problem [`mo-402670`](https://lefttosolve.com/p/mo-402670) has the formal target `statements/mo-402670.lean` (committed 29 Nov 2026 according to the GitHub history page; present at the 3 Dec 2026 base of the proof PR). It defines `room s p P` as the minimum over the columns of a new row of length $`p`$ of the remaining capacity $`s-b`$ below the forbidden pair (zero when $`b=s+1`$), and `total s` as the nested sum over multiplicities of $`1,2,4,\dots`$ up to $`2^{\lfloor\log_2(2s-1)\rfloor}`$ with each multiplicity in $`0,\dots,`$`room`; it asserts that `total s` counts the binary $`(s,s+1)`$-cores for every $`s\ge1`$ and that `total 13 = 1233`. That is the same clipped recursion as here, computed column by column instead of block by block. A Lean proof was accepted from [PR #215173](https://github.com/lefttosolve2/open-math-agents/pull/215173) (`proofs/mo-402670.lean`, commit dated 2026-12-06 19:07 UTC). So the exact all-$`s`$ recursion and the value 1233 were publicly asserted before this collection and proved in Lean in parallel with it. Only this file has the growth law (ii), and the $`s`$-core version of (i) and (ii). The finiteness bounds (a repeated part of multiplicity $`m`$ gives hooks $`1,\dots,m`$; a gap $`\ge k`$ between consecutive parts gives a $`k`$-hook) are Stanley's comments in the thread, and the values $`f_s`$ for $`s\le12`$ and $`c_s`$ for $`s\le12`$ are K. Fabian's comments there (his $`f_{13},\dots,f_{20}`$ and $`c_{13},\dots`$ are too small, presumably from a size cutoff).

*Original paragraph.*

The author's thread and Richard Stanley credit the multiplicity/consecutive-gap observations; those are not novel. [Anderson's core-partition theory](https://doi.org/10.1016/S0012-365X(01)00343-0) concerns unrestricted simultaneous cores and does not directly impose dyadic part sizes. The [Left to Solve record](https://lefttosolve.com/p/mo-402670) already records the numeral 1233 in its formal target and reports a proof submission, but no accepted proof was shown in the checked record; its displayed signature does not state the logarithmic growth law or identify the implementation of its function named total. No matching closed block-cap recurrence and asymptotic was located in the original discussion, previous waves, or indexed literature and public proof sources. The all-parameter recurrence and leading logarithmic growth, rather than a list of first terms, are the claims for this entry.

## Reproducibility

Role: **SANITY-ONLY** (the recursion and the growth law are proved in the text). Added by the verification campaign:

```
cd results/enumerative-combinatorics/wave-46-7-dyadic-simultaneous-core-counts
python3 checks/check_binary_cores.py        # s <= 16, about 35 s
python3 checks/check_binary_cores.py 20     # s <= 20, about 7 min
```

Python 3 standard library only. For every $`s`$ up to the bound it computes $`f_s`$ and $`c_s`$ twice, by a depth-first search that recomputes all hook lengths from the Young diagram (part sizes up to $`4s`$ allowed, so the bound $`2(s-1)`$ is tested rather than assumed) and by the clipped formula, asserts equality, and asserts the bounds $`(\lfloor s/(2J')\rfloor+1)^{J'}\le f_s,c_s\le s^{J}`$ used in the growth proof. Output for the argument 20:

```
f_s  (binary (s,s+1)-cores, s=1..20): [1, 2, 4, 9, 19, 33, 62, 109, 220, 362, 543, 772, 1233, 1886, 2821, 4119, 7931, 12310, 17380, 23281]
c_s  (binary s-cores,       s=1..20): [1, 3, 9, 19, 53, 93, 161, 265, 664, 1118, 1638, 2236, 3288, 4793, 6871, 9658, 21978, 35331, 49907, 65916]
brute force and clipped formula agree for all s <= 20
```
