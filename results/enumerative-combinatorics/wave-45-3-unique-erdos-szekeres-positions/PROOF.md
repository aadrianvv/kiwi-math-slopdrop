> **ID:** `Wave 45.3` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2012
> **Target / Source:** [MathOverflow 91959](https://mathoverflow.net/q/91959)
> **Verification Status:** ✅ `wave45_3_ranked_closure` proves the complete ranked characterization, exact position-set count, executable rolling-count correctness, and explicit `47*n^4` scalar-arithmetic bound in Lean 4. [Full scope and strict seven-module replay](../../../formalization/WAVE45-3-UNIQUE-POSITIONS-SCOPE.md), with 15 allowed-axiom reports.
> **Scope & Prior-Work Credit:** Prior Lean proof in open-math-agents treats the n=2 first-position constraint (and MO thread reports first-position work). Retained scope: arbitrary-n characterization and exact count.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-45-3.md)

---

# Exact positions of the unique Erdős–Szekeres subsequence

**Target:** [WangYao, MathOverflow 91959 (2012)](https://mathoverflow.net/questions/91959/), asking how many $`(n+1)`$-subsets of positions in a permutation of length $`n^2+1`$ can be the unique monotone subsequence of length $`n+1`$. This gives both an explicit membership test and an $`O(n^4)`$ arithmetic-operation count. It counts subsets, not the permutations realizing them. In the question's terms (MO 91959, posted 2012-03-22, unanswered), a permutation of length $`n^2+1`$ is *extremal* if it has exactly one monotone (increasing or decreasing) subsequence of length $`n+1`$, and a set $`E=\{e_1<\dots<e_{n+1}\}\subseteq[n^2+1]`$ of positions is counted if some extremal permutation has its unique such subsequence at $`E`$; the question asks for the number of such $`E`$ among all $`\binom{n^2+1}{n+1}`$. The theorem below answers it for every $`n\ge1`$ by the criterion (1) and the exact formula of the counting section (values $`1,4,49,1511,68776,\dots`$ for $`n=1,2,\dots`$). The asker's example $`E=\{1,2,3,8\}`$, $`n=3`$, satisfies (1) with $`c=1`$, and the asker's non-example $`\{1,2,3,9\}`$ violates it.

## Characterization

Put $`N=n^2+1`$, $`r=n+1`$, and write the proposed positions as $`e_1<\cdots<e_r`$, with $`k_a=e_a-a`$. The set is realizable if and only if at least one $`c\in[1,n]`$ satisfies, simultaneously for $`1\le a\le r`$,

```math
(c-1)\min(a,n)\le k_a\le n(c-1)+(n-c)\max(a-2,0). \qquad (1)
```

For example, if $`e_1=1`$, then $`c=1`$, $`e_2=2`$, and the upper bounds become exactly $`e_a\le (a-2)n+2`$ for $`a\ge 2`$, the special case discussed by the asker.

### Necessity

Complement the values if necessary so the unique subsequence is increasing. Label each point by $`(i,b)`$, the lengths of its longest increasing and decreasing subsequences ending there. Distinct points have different labels: whichever is earlier extends either an increasing or a decreasing subsequence to the later point. The decreasing length is at most $`n`$, and only the final point of the unique longest increasing subsequence has increasing length $`r`$. Thus the labels are the complete square $`[n]^2`$ and a single extra label $`(r,c)`$.

In a fixed column $`b`$, positions and values both increase with $`i`$: two such points cannot be a decreasing pair in position order, because they share the decreasing rank. In a fixed row $`i`$, positions increase with $`b`$, and values decrease. More generally, if $`i\le j`$ and $`b\le d`$, a distinct point $`(i,b)`$ must precede $`(j,d)`$ in position: the opposite order would force one of the latter's ranks to be strictly smaller. Also if $`i<j`$ and $`b>d`$, the value at $`(i,b)`$ is smaller than the value at $`(j,d)`$: if larger, whichever point is earlier yields either impossible increasing ranks or impossible decreasing ranks.

The whole column $`c`$ is therefore the unique increasing subsequence, so its points occur at positions $`e_a`$. Before $`(a,c)`$ there must be every point to its left in rows $`1,\ldots,\min(a,n)`$, giving the left bound. For each $`1\le i\le n`$ and $`b>c`$, the value at $`(i,b)`$ is less than the value at $`(i+1,c)`$. If that point also occurred earlier, its own increasing prefix of length $`i`$ could be followed by the column-$`c`$ suffix starting at row $`i+1`$, creating a second length-$`r`$ subsequence. Hence $`(i,b)`$ occurs after $`(i+1,c)`$. Only right-side rows $`i\le a-2`$ can contribute before $`(a,c)`$, giving the right bound.

### Sufficiency and explicit witness

Place column $`c`$ in the prescribed positions. In the other slots place all left-side cells, then all right-side cells, each side in increasing row order and, inside a row, increasing column order. In each column values increase with row, and every value in column $`b`$ exceeds every value in column $`b+1`$; assign ranks $`1,\ldots,N`$ by this rule.

The left inequality ensures that every left cell in row $`i`$ occurs before $`(i,c)`$; the right inequality ensures that every right cell in row $`i`$ occurs after $`(i+1,c)`$. Thus the positions respect the coordinatewise (row, column) ordering on all cells: within each side this is automatic, between opposite sides it holds by construction, and for pairs involving the marked column it follows from these two precedence properties. Every increasing pair strictly increases row: it either stays in a column or moves to a smaller column, and in the latter case a nonincreasing row would contradict the coordinatewise position ordering. Every decreasing pair strictly increases column, so there is no decreasing subsequence of length $`r`$. Any length-$`r`$ increasing subsequence must visit every row and end at $`(r,c)`$. It cannot enter column $`c`$ from a smaller column since that would decrease the value, or from the preceding row in a larger column since that cell appears after the needed target. Working backwards, it is exactly column $`c`$.

## Exact count without double-counting

For $`1\le d\le c\le n`$, let $`F(c,d)`$ count weakly increasing sequences $`k_1,\ldots,k_r`$ satisfying the lower bounds of (1) with column $`c`$ and upper bounds with column $`d`$. Compute it by

```math
f_0(0)=1,\quad f_0(t)=0\ (t>0),\qquad
f_a(t)=\mathbf1_{\{L_a(c)\le t\le U_a(d)\}}\sum_{s=0}^{t}f_{a-1}(s),
\qquad F(c,d)=\sum_{t=0}^{n(n-1)}f_r(t).
```

The bound $`t\le n(n-1)`$ is simply the number of unmarked positions. Both $`L_a(c)`$ and $`U_a(c)`$ increase in $`c`$, so for a given sequence its feasible columns form an integer interval. Counting that interval's vertices minus its adjacent pairs counts it once (or zero when empty). The exact answer is

```math
\sum_{c=1}^n F(c,c)-\sum_{c=1}^{n-1}F(c+1,c).
```

Each of these $`2n-1`$ DPs uses prefix sums over $`O(n)`$ stages and $`O(n^2)`$ possible values, giving $`O(n^4)`$ arithmetic operations and $`O(n^2)`$ array storage.

## Prior art boundaries

The square rank labeling is the classical proof of the Erdős–Szekeres theorem (A. Seidenberg, *A simple proof of a theorem of Erdős and Szekeres*, J. London Math. Soc. 34 (1959) 352); for enumeration and typical shape of the square extremizers see [Romik, Permutations with short monotone subsequences](https://dmtcs.episciences.org/articles/3421). [Myers, The minimum number of monotone subsequences](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v9i2r4), studies multiplicities and considerably longer permutations. Neither source located gives the prescribed-position bands or counts distinct position sets. The question itself already reports a polynomial decision algorithm without the requested count and gives the special case starting at position 1. Searches by title, question ID, and mathematical scope in the literature and indexed public Lean/agent repositories returned no matching enumeration. This is a draft with no matching prior answer located, not a certified priority claim. **What is new:** the band criterion (1) for every $`n`$, the realizing construction, and the exact $`O(n^4)`$ count of position sets; the verification campaign (2026-12) also found no earlier treatment.

**Lean coverage and reproducibility.** The characterization (both directions), the realizing permutations, the exact count and the $`O(n^4)`$ arithmetic bound of a rolling evaluator are Lean-checked (`KiwiLean/Wave45_3UniquePositions.lean`; see [`formalization/SCOPES.md`](../../../formalization/SCOPES.md)). The rectangular extension and the asymptotic section below are **not** formalized and are companions outside the ranked claim. The bundled script is `SANITY-ONLY`: `python3 checks/replay-unique-es-positions.py` (standard library, about 5 s) cross-checks the criterion, the construction and the count for $`n\le5`$ and prints the counts for $`n\le20`$; its last line begins `n=1..20: [1, 4, 49, 1511, 68776, 3511745, …`.

### Rectangular extension (same result, not a separate slot)

For a permutation of length $`uv+1`$, requiring a unique increasing subsequence of length $`u+1`$ and no decreasing subsequence of length $`v+1`$, the same proof uses a $`u`$-row, $`v`$-column grid and one extra cell. The pin conditions are

```math
(c-1)\min(a,u)\le e_a-a\le u(c-1)+(v-c)\max(a-2,0),
\quad 1\le a\le u+1,\quad 1\le c\le v.
```

The same adjacent-intersection recurrence counts position subsets. A single set of proposed positions can be tested in $`O(u)`$ arithmetic operations by intersecting the lower and upper integer constraints on $`c`$, since each displayed side is affine in $`c`$, with nonzero positive slope.

## Asymptotic: half of all position sets are feasible

Let $`A_n`$ be the exact count above. Then

```math
\frac{A_n}{\binom{n^2+1}{n+1}}
=\frac12+O\!\left(\sqrt{\frac{\log n}{n}}\right).
```

The following proof uses the pin characterization, not random extremal permutations.

Write $`g_0,\ldots,g_r`$ for the unmarked gaps of a uniformly random set of $`r=n+1`$ pinned positions. These gaps are uniform over weak compositions of $`M=n(n-1)`$ into $`D=n+2`$ parts. Let $`X_n`$ and $`Y_n`$ be the minimum averages of the first and last $`j`$ gaps, respectively, over $`1\le j\le n`$. Since $`k_a`$ is the sum of the first $`a`$ gaps, the lower inequalities in (1) are exactly $`c-1\le X_n`$; the extra inequality at $`a=n+1`$ is redundant. Subtract the upper inequalities from $`M`$: at $`a\ge2`$ the last $`j=n+2-a`$ gaps must have average at least $`n-c`$, and at $`a=1`$ the requirement is redundant because it counts one extra gap. Thus feasibility means precisely

```math
\lfloor X_n\rfloor+\lfloor Y_n\rfloor\ge n-1.
```

**Continuous edge law.** For independent mean-one exponentials $`E_i`$, the variable $`U=\inf_{j\ge1}j^{-1}\sum_{i=1}^{j}E_i`$ is uniform on $`[0,1]`$. For $`0<t<1`$, regard the sums as rate-one Poisson arrival times. For each of the first $`k`$ times to exceed $`it`$, the counts $`P_1,\ldots,P_k`$ in intervals of length $`t`$ must satisfy $`\sum_{i=1}^j(1-P_i)>0`$ for every $`j\le k`$. The Dvoretzky–Motzkin cycle lemma (Duke Math. J. 14 (1947) 305–313; see also [Dershowitz–Zaks, *Patterns in trees*, MIT TM-271](https://groups.csail.mit.edu/tds/papers/Zaks/TM-271.pdf)) counts exactly $`(k-\sum_i P_i)_+`$ good rotation starts (including repeated words with their separate starts). By cyclic invariance the probability equals $`\mathbb E[(1-k^{-1}\sum_iP_i)_+]`$, which tends to $`1-t`$ by bounded convergence and the strong law. Strict inequalities versus the infimum do not matter at $`t<1`$: the means converge to 1, so if the infimum is $`t`$, it is attained at a finite index and this has probability zero. The same strong law ensures $`U\le1`$.

**Coupling the two edges.** Take $`D`$ independent mean-one exponentials and, conditional on them, generate a multinomial composition of $`M`$ with probabilities given by these exponentials normalized by their total $`T`$. The resulting composition is uniform: normalization gives Dirichlet$`(1,\ldots,1)`$; integrating the multinomial mass gives the same $`M!\,(D-1)!/(M+D-1)!`$ for every composition. For either edge and each $`j\le n`$, let $`B_j`$ be the average of its first $`j`$ exponentials, and $`G_j`$ the sum of the corresponding gaps. The conditional mean of $`G_j/(jn)`$ is $`B_j M/(nT)`$.

Set $`\varepsilon=C\sqrt{\log n/n}`$ with a large absolute constant $`C`$. With probability $`1-O(n^{-2})`$, $`M/(nT)`$ differs from 1 by $`O(\varepsilon)`$ by exponential concentration, since $`M/n=n-1`$ and $`D=n+2`$. Conditional on this event, if $`B_j\le4`$, a binomial Bernstein bound gives $`|G_j/(jn)-B_j|=O(\varepsilon)`$ except on an event of probability $`O(e^{-cjn\varepsilon^2})`$, uniformly in the exponentials in this range. If $`B_j>4`$, the same binomial lower-tail bound gives $`G_j/(jn)>2`$ except with probability $`O(e^{-cjn})`$. Sum both estimates over $`j`$ and the two edges. Because the complete edge averages at $`j=n`$ are less than 2 by exponential concentration, none of the terms with $`B_j>4`$ affects either minimum on the resulting high-probability event.

To compare the exponential minima to independent infinite ones, set $`K=\lfloor n/3\rfloor`$. The first and last $`K`$ exponential variables are disjoint, and may be continued separately with fresh independent exponentials. On each original edge and on each extended sequence, the probability of some $`j>K`$ with $`B_j<1-\varepsilon`$ is $`O(n^{-2})`$, since the individual bound is $`e^{-c j\varepsilon^2}`$ and $`C`$ can be taken large. The independent infinite minimum is below $`1-\varepsilon`$ except with probability $`\varepsilon`$, by the uniform law. Outside these exceptional events all four minima occur on their corresponding first $`K`$ entries, so the pair $`(X_n/n,Y_n/n)`$ is within $`O(\varepsilon)`$ of two independent uniforms $`U,V`$, with total failure probability $`O(\varepsilon)`$. The last comparison absorbs the $`O(1/n)`$ effect of the floors. Since $`U+V`$ has bounded density and $`\Pr(U+V\ge1)=1/2`$, the claim follows.

This is a companion to Wave 45.3, not a separate wave entry. The cycle lemma, Dirichlet representation and tail bounds are standard; the limiting density concerns the position sets in the stated extremal question.
