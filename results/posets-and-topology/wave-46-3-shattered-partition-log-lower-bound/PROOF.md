> **ID:** `Wave 46.3` · **Category:** Result on Externally Posed Problem
> **Field:** Posets, set systems and topology · **Source Year:** 2015
> **Target / Source:** [MathOverflow 220321](https://mathoverflow.net/q/220321)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Prior open-math-agents Lean disproof uses degenerate empty family; retained scope is the substantive nondegenerate Omega(log n) lower bound.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-46-3.md)

---

# Logarithmically many shattered parts can be necessary
**Answer to [Mark Lewko, MathOverflow 220321](https://mathoverflow.net/questions/220321/is-there-a-decomposition-strengthening-of-the-sauer-shelah-lemma?r=31) (2015).** For every fixed $`0<c<1`$, the worst-case minimum number of parts is $`\Theta_c(\log n)`$, not merely unbounded. Interpret the strict projection condition on nonempty coordinate sets, as intended; on the empty set it is impossible. A harmless alternative is to require equality on that set. For $`c\ge1`$ there are no positive-dimensional examples with the strict hypothesis.

## Statement

*Source* (Lewko, MO 220321, 2015; no answers or comments as of 2026-12-11): for $`S\subseteq\{-1,1\}^n`$ and $`A\subseteq[n]`$ let $`P_A(S)`$ be the coordinate projection. "Assume that $`|P_A(S)|>2^{c|A|}`$ for every $`A`$ and some fixed positive constant $`c`$. Does it follow that $`[n]`$ can be partitioned into a finite number (say, $`M:=M(c)`$) of sets $`B_1,\dots,B_M`$ such that $`|P_{B_i}(S)|=2^{|B_i|}`$?" The question notes that iterating Sauer–Shelah gives $`O(\log n)`$ parts and asks whether $`\log n`$ can be removed or reduced.

*Conventions.* The hypothesis is imposed for nonempty $`A`$ only (for $`A=\emptyset`$ the strict inequality $`|P_\emptyset(S)|>1`$ is impossible, so read literally the hypothesis is never satisfied). For $`S`$ satisfying it, let $`M(S)`$ be the least number of parts in a partition of $`[n]`$ into sets shattered by $`S`$.

**Theorem.** Fix $`0<c<1`$. (i) For every $`n\ge 1`$ and every $`S\subseteq\{0,1\}^n`$ with $`|P_A(S)|>2^{c|A|}`$ for all nonempty $`A\subseteq[n]`$, $`M(S)=O_c(\log(n+1))`$. (ii) For every integer $`q\ge2`$ with $`1-1/q>c`$ and every $`n`$ there is such an $`S`$ with $`M(S)\ge\lceil\log_q t\rceil`$, where $`t`$ is the largest integer with $`\binom t2\le n`$; hence $`\max_S M(S)=\Theta_c(\log n)`$ and the answer to the question is negative: no bound $`M(c)`$ exists, and $`\log n`$ cannot be reduced beyond a constant factor. For $`c\ge1`$ no $`S`$ with $`n\ge1`$ satisfies the hypothesis.

## Construction and the exact minimum for it

Identify binary vectors with subsets of their coordinates. Choose an integer $`q\ge2`$ with $`1-1/q>c`$. Take the coordinates to be the $`\binom{t}{2}`$ edges of the complete graph on $`t`$ vertices, and let $`\mathcal S`$ consist of all edge sets whose graphs are properly colorable with at most $`q`$ colors.

For any coordinate set $`A`$, its projection is precisely the family of $`q`$-colorable subsets of $`A`$: intersecting with $`A`$ preserves $`q`$-colorability, and any $`q`$-colorable subset of $`A`$ itself belongs to $`\mathcal S`$. Assign to every underlying graph vertex an independent uniform color from $`[q]`$. The bichromatic edges of $`A`$ then form a $`q`$-colorable subset, and their expected number is $`(1-1/q)|A|`$. Some assignment therefore leaves a subset of at least that size. All its subsets appear in the projection, so for nonempty $`A`$

```math
|\{B\cap A:B\in\mathcal S\}|\ge 2^{(1-1/q)|A|}>2^{c|A|}.
```

A part $`B`$ of the coordinate set is shattered exactly when its entire edge set is $`q`$-colorable: the only-if follows by asking for the all-one pattern, and the if follows by downward closure. If the edges of $`K_t`$ are partitioned into $`M`$ such parts, choose a proper $`q`$-coloring on each part. The $`M`$-tuple of colors attached to each vertex must distinguish every two vertices, because their edge belongs to one of the parts. Consequently $`t\le q^M`$. Conversely, label the $`t`$ vertices by distinct strings in $`[q]^M`$ for $`M=\lceil\log_q t\rceil`$, and put each edge in the first position where its endpoint strings differ. Each part is $`q`$-colorable by that digit. The exact minimum is therefore $`\lceil\log_q t\rceil`$.

For arbitrary $`n`$, take the largest $`t`$ with $`\binom t2\le n`$ and add $`n-\binom t2`$ independent free coordinates. This preserves the projection lower bound (a free coordinate supplies both patterns) and cannot lower the original decomposition number, since restriction of shattered sets to old coordinates remains shattered. This gives $`\Omega_c(\log n)`$.

## Upper bound

Choose $`\delta\in(0,1/2)`$ whose binary entropy $`h_2(\delta)<c`$. In every nonempty residual set of $`a`$ coordinates, the hypothesis gives more than $`2^{ca}`$ patterns. If its VC dimension were less than $`\delta a`$, the usual Sauer–Shelah bound and the binomial tail inequality would give at most $`\sum_{j\le \delta a}\binom aj\le 2^{h_2(\delta)a}`$ patterns. So there is a shattered subset of at least $`\delta a`$ coordinates at each step. Removing it repeatedly exhausts the set in $`O_c(\log(n+1))`$ steps. This is the upper argument already suggested in the question, not a new ingredient.

## Prior work and what is new

**Credited ingredients.** The upper bound is the iteration of the Sauer–Shelah lemma (Sauer 1972; Shelah 1972) suggested in the question itself, with the standard entropy bound $`\sum_{j\le\delta a}\binom aj\le 2^{h_2(\delta)a}`$ for $`\delta\le1/2`$. The fact that the edges of $`K_t`$ can be partitioned into $`M`$ $`q`$-colorable graphs if and only if $`t\le q^M`$ is classical (product colorings; for $`q=2`$ it is Harary–Hsu–Miller, *The biparticity of a graph*, J. Graph Theory 1 (1977) 131–133). The random-coloring bound (a $`q`$-colorable subgraph with at least a $`(1-1/q)`$ fraction of the edges) is standard.

**What is new.** Using the family of $`q`$-colorable edge sets of $`K_t`$ as $`S`$, so that "shattered" means "$`q`$-colorable", which turns the question into the product-coloring bound and gives the matching $`\Omega_c(\log n)`$ lower bound. No earlier answer was found (searches recorded in the [review report](../../../review/reports/wave-46-3.md)).

**Original notes on priority and scope.**

The [Left to Solve record for MO220321](https://lefttosolve.com/p/mo-220321) labels its Lean PR 89395 a refutation of a mis-stated version: that proof exploits the zero-dimensional empty-family case and leaves positive-dimensional nonempty examples untouched. A later account activity lists a separate step, but no matching substantive refutation or logarithmic bound was exposed on the public problem page. Searches for the exact ID, author, coordinate-trace/graph-coloring equivalence, and indexed proof repositories found no matching nondegenerate $`\Theta_c(\log n)`$ result; priority is provisional. The lower bound uses ordinary graph coloring, not any novel property of the Sauer–Shelah lemma.

## Reproducibility

No computation is used or bundled.
