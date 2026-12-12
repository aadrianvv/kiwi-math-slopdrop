> **ID:** `Wave 43.2` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2026
> **Target / Source:** [MathOverflow 508213](https://mathoverflow.net/q/508213)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay-positive-alternating-prefixes.py`](checks/replay-positive-alternating-prefixes.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-43-2.md)

---

# Positive alternating prefixes are strongly NP-complete

**Target.** Lasse Rempe, [MathOverflow 508213](https://mathoverflow.net/questions/508213/complexity-of-finding-a-permutation-involving-alternating-sums), asks whether the following problem with unary inputs is in P or NP-complete. Given positive integers, is there an ordering $`a_1,\ldots,a_n`$ for which $`x_i=a_i-x_{i-1}`$, $`x_0=0`$, satisfies $`x_1,\ldots,x_{n-1}>0`$ and $`x_n=0`$? This is precisely the posted changing-sign alternating-prefix problem. It is not [MathOverflow 508186](https://mathoverflow.net/questions/508186/), where the earlier partial sum retains its sign and Jeřábek's ordering argument applies.

**Theorem.** The problem is NP-complete even with unary input, odd length, exactly two copies of 1, all other labels even, and at least $`(n-1)/2`$ equal labels.

**Proof.** Verify a proposed ordering in polynomial time. For hardness start with strongly NP-complete [3-PARTITION](https://doi.org/10.1137/0204035): $`3t`$ positive integers $`v_i`$ totaling $`tB`$, with $`B/4<v_i<B/2`$. Put $`m=4t+3`$, $`K=4m-1`$, $`q=3B+1`$. Take the following multiset of $`2m+1`$ integers:
- two copies of 1;
- $`m`$ copies of the distinguished label $`2(Kq+4)`$;
- one label $`2K(q+d)`$ for each of the $`m-1`$ increments $`d`$ in

```math
\{3v_i : 1\le i\le 3t\}\ \cup\
\{-3B \text{ with multiplicity } t\}\ \cup\ \{1,\,3B+1\}.
```

Every remaining label is even and positive, since the smallest $`q+d`$ is 1. The sum of the increments is $`q+1`$.

Any valid ordering has the two 1s as its endpoints: an interior label is the sum of its two adjacent positive integer states, so cannot be 1. After dividing labels and states by 2, the endpoint labels are both $`1/2`$ and the interior labels are integers. Write $`e`$ for the number of distinguished labels at even positions. The alternating total (odd minus even) is 0; modulo $`K`$ this gives $`1+4(m-2e)\equiv0`$. Since $`4m\equiv1\bmod K`$, multiplication by $`m`$ gives $`2(m-e)\equiv0\bmod K`$. As $`0\le 2(m-e)\le2m<K`$, $`e=m`$; precisely the distinguished labels occupy the even positions.

Write the remaining interior labels in their induced order as $`2K(q+d_1),\ldots,2K(q+d_{m-1})`$, and set $`S_0=0`$ and $`S_j=d_1+\cdots+d_j`$. After division by 2 the states at positions $`2j+1`$ and $`2j+2`$ are

```math
KS_j+\tfrac12-4j,\qquad K(q-S_j)+4(j+1)-\tfrac12
\quad(0\le j\le m-1).
```

For $`1\le j\le m-2`$, the first state is positive exactly when $`S_j\ge1`$ and the second is positive exactly when $`S_j\le q`$, because the corrections have absolute value strictly below $`K`$ and opposite signs. At $`j=0`$ both are positive. At $`j=m-1`$ we have $`S_{m-1}=q+1`$; the odd state is positive and the even state is $`1/2`$, so the last label closes the walk. Thus the original ordering exists exactly when the increments can be ordered with every interior total in $`[1,q]`$.

If there is a 3-partition, order the increments as $`+1`$, then each triple of positive entries followed by $`-3B`$, then $`+(3B+1)`$. The interior totals stay in $`[1,3B+1]`$.

Conversely, write $`S_j=3T_j+r_j`$ with $`0\le r_j\le2`$. All totals, including endpoints, lie in $`[0,3B+2]`$, so $`T_j\in[0,B]`$. The residue $`r_j`$ is precisely the number (0, 1, or 2) of exceptional increments seen so far. The small exceptional increment $`+1`$ does not change $`T_j`$; the large one $`+(3B+1)`$ increases $`T_j`$ by $`B`$, necessarily taking it from 0 to $`B`$. Each ordinary negative increment decreases $`T_j`$ by $`B`$, necessarily taking it from $`B`$ to 0. Ordinary positives increment $`T_j`$ by the corresponding $`v_i`$. Split the walk at its $`t`$ negative increments. In each of the $`t+1`$ resulting blocks the coordinate goes from 0 to $`B`$, with nondecreasing increments. The block containing the large exceptional increment has no $`v_i`$, and each of the other $`t`$ blocks has $`v_i`$ summing to $`B`$. The strict size constraints force exactly three per block.

There are $`O(t)`$ labels and each is $`O(tB)`$, so the unary reduction is polynomial in the unary 3-PARTITION input length. This proves NP-completeness in the asked encoding.

**Prior work and what is new.** The only external ingredient is the strong NP-completeness of 3-PARTITION (Garey–Johnson, SIAM J. Comput. 4 (1975) 397–411); the reduction (modular forcing of the distinguished labels to the even positions, then a bounded-window increment walk) is written out in full here. As of 11 December 2026 MathOverflow 508213 (posted 16 February 2026) has no answers or comments; the sibling question 508186 has Jeřábek's polynomial-time answer for the non-reflected variant, which does not apply here. Searches of arXiv, Zenodo and the web found no other treatment. New here: strong NP-completeness of the problem as asked.

The original thread and the adjacent solved variant were inspected. Searches Dec 8, 2026 on the exact identifier/title, reflected-prefix recurrence, 3-PARTITION reduction and public Lean/agent solution indexes surfaced no matching solution to 508213. The Wave 42 screen considered the edge-sum walk but did not solve or book it. This is a complete draft, not a priority certification.

**Replay** (sanity only; the proof uses no computation). `python3 checks/replay-positive-alternating-prefixes.py` (standard library, about 2 s) prints `331 3-partition instances (including 94 no-instances) matched the induced stock-walk test; 75 also matched direct full-ordering search.` It enumerates every 3-PARTITION instance with $`t\le3`$, $`6\le B\le23`$, $`B/4<v_i<B/2`$, and compares a brute-force triple partition with the increment-walk criterion. The replay ran 331 3-PARTITION instances, including 94 no-instances, against a separate dynamic search of the increment ordering. On 75 of those instances it also searched directly over all allowed orderings of the original labels without assuming the modular reduction.
