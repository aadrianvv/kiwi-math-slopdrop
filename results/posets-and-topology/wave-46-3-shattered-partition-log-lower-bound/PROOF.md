> **ID:** `Wave 46.3` · **Category:** Result on Externally Posed Problem
> **Field:** Posets, set systems and topology · **Source Year:** 2015
> **Target / Source:** [MathOverflow 220321](https://mathoverflow.net/q/220321)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Prior open-math-agents Lean disproof uses degenerate empty family; retained scope is the substantive nondegenerate Omega(log n) lower bound.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# Logarithmically many shattered parts can be necessary
**Answer to [Mark Lewko, MathOverflow 220321](https://mathoverflow.net/questions/220321/is-there-a-decomposition-strengthening-of-the-sauer-shelah-lemma?r=31) (2015).** For every fixed $`0<c<1`$, the worst-case minimum number of parts is $`\Theta_c(\log n)`$, not merely unbounded. Interpret the strict projection condition on nonempty coordinate sets, as intended; on the empty set it is impossible. A harmless alternative is to require equality on that set. For $`c\ge1`$ there are no positive-dimensional examples with the strict hypothesis.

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

## Prior and scope

The [Left to Solve record for MO220321](https://lefttosolve.com/p/mo-220321) labels its Lean PR 89395 a refutation of a mis-stated version: that proof exploits the zero-dimensional empty-family case and leaves positive-dimensional nonempty examples untouched. A later account activity lists a separate step, but no matching substantive refutation or logarithmic bound was exposed on the public problem page. Searches for the exact ID, author, coordinate-trace/graph-coloring equivalence, and indexed proof repositories found no matching nondegenerate $`\Theta_c(\log n)`$ result; priority is provisional. The lower bound uses ordinary graph coloring, not any novel property of the Sauer–Shelah lemma.
