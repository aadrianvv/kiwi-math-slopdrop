> **ID:** `Wave 53.1` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2026
> **Target / Source:** [Guillaume Chapuy, OWR 2026, Problem 4 (pp. 145–146; DOI:10.4171/OWR/2026/2)](https://doi.org/10.4171/OWR/2026/2)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/word_trees.py`](checks/word_trees.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Arbitrary nonempty two-letter word for Chapuy OWR 2026 Problem 4 (Ferudun 2026 singleton/AB examples credited separately; total variation unclaimed).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# 53.01 | Counting word-trees for arbitrary words

**Original source and scope.** Guillaume Chapuy, Problem 4, pp. 145–146 of
[Oberwolfach Report 2/2026](https://doi.org/10.4171/OWR/2026/2), asks for a
formula, recurrence, or functional equation for exact enumeration. This answers
that clause for every nonempty two-letter word, not the separate total-variation
question. Prior exact AB and singleton-letter results:
[Alper Ferudun, 2026](https://doi.org/10.5281/zenodo.23678591). No claim of
polynomial runtime, nor of priority for ordinary signed cycle inclusion–exclusion.

## Cycle-type formula

Let $`n\ge1`$. Choose any $`A,B:[n]\to[n]`$ and take $`F`$ to be the map given by
following the letters of $`W`$ in order (reverse the printed string if composition
notation acts right-to-left). A word-tree has exactly one periodic point of $`F`$.

For each multiset of lengths `lambda` summing to $`r<n`$, write $`a_j`$ for the
multiplicity of length $`j`$, $`z_\lambda=\prod_j j^{a_j}a_j!`$, and $`m=r+1`$.
Fix abstract label anchors $`0,\ldots,m-1`$. Let $`\tau`$ fix 0 and have cycle
type $`\lambda`$ on the other anchors. Form one directed length-$`k=|W|`$
chain for each anchor $`i`$, with its first position anchored at $`i`$ and last
at $`\tau(i)`$; edge colors are the letters of $`W`$.

Use all set partitions of these positions with these restrictions:
1. Each anchor's positions are identified, but different anchors stay distinct.
2. Whenever two edges of the same color start in one block, their ends must
   also lie in one block.

For a valid partition $`\pi`$, let $`b(\pi)`$ count its blocks and let $`d(\pi)`$
count distinct pairs *(source block, edge color)* appearing in the chains. Put

```math
E_{n,W}(\lambda)=\sum_{\pi}(n-m)_{b(\pi)-m} n^{2n-d(\pi)}.
```

Use the falling factorial convention that $`(s)_a=0`$ for $`a>s`$, and omit
those summands before exponentiation. The desired exact count is

```math
\boxed{T_W(n)=n\sum_{r=0}^{n-1}{n-1\choose r}
\sum_{\lambda\vdash r}
\frac{r!}{z_\lambda}(-1)^{\sum_j a_j}E_{n,W}(\lambda).}
```

The inner chain profiles, grouped by the two integers $`b,d`$, are independent
of $`n`$, and are reusable across $`n`$. This is a cycle-type sum over partial
constraints, not a sum over all pairs of functions tested for the desired
property.

**Proof.** Fix label 0 as the intended periodic point and require $`F(0)=0`$.
Use inclusion–exclusion over all directed cycles of $`F`$ not containing 0,
including other loops. Distinct simple directed cycles in a function are either
vertex-disjoint or cannot simultaneously occur: once they meet, outgoing
determinism makes their entire cycles identical. Thus a surviving intersection
event consists of disjoint cycles of total size $`r`$ on the $`n-1`$ other
labels; its sign is minus one raised to the number of cycles. After choosing
these $`r`$ labels, the number with type $`\lambda`$ is $`r!/z_\lambda`$;
simultaneous relabeling gives all of them the same intersection count.

For the representative, a pair of functions satisfying the event determines a
unique equality partition of all chain positions. Conversely, every valid
partition with $`b\le n`$ can be realized by assigning distinct labels to its
$`b-m`$ free blocks in $`(n-m)_{b-m}`$ ways. The colored edges force
$`d`$ independent function entries, consistently by condition 2. All other
$`2n-d`$ entries remain free, yielding the stated factor of $`n`$. Conversely,
the forced entries ensure that following every chain realizes precisely the
assigned labels, so there is no double counting. Inclusion–exclusion removes
every other cycle. Finally, the $`n`$ possible unique roots are disjoint, giving
the outside factor of $`n`$. This argument does not require a primitive word.

## Companion full joint cycle-count enumerator

For a partition `lambda` of $`m\le n`$ use the same expression with **no**
distinguished fixed anchor, so all $`m`$ anchors are arranged in its cycles;
call the resulting quantity $`\widetilde E_{n,W}(\lambda)`$. If $`C_j(F)`$
counts the $`j`$-cycles, then

```math
\sum_{A,B}\prod_j u_j^{C_j(F)}
=\sum_{m=0}^n\sum_{\lambda\vdash m}
\frac{(n)_m}{z_\lambda}\widetilde E_{n,W}(\lambda)
\prod_j(u_j-1)^{a_j}.
```

Indeed, at a fixed pair $`A,B`$, expanding one factor $`1+(u_j-1)`$ per
cycle selects exactly the disjoint families counted on the right. This records
the full finite cycle profile, but does not answer total variation between
the laws of the entire maps.

## Replays and limits

`checks/word_trees.py` grows the canonical partition along the chains. At an
unset transition it chooses an existing label block or the next new block.
Restricted growth gives each equality partition once; the falling factorial
restores the labels. For eight words it agrees with independent direct pair
enumeration through $`n=4`$, and two words with both letters repeated agree with
a separate literal C++ replay at $`n=5`$. The formula also returns, at $`n=6`$,
1,053,855,936 for AABB and 1,167,146,496 for AABAB. For AB it matches the known
$`(2n-1)n^{2n-2}`$, obtained by orienting a spanning tree of the complete
bipartite $`K_{n,n}`$ toward one of its $`2n-1`$ undirected edges and making that
edge a directed two-cycle. The general formula need not be competitive with
prior closed forms for particular words, or even with brute force for some
inputs. Its content is the general structural, reusable partition reduction,
not a new complexity bound.
