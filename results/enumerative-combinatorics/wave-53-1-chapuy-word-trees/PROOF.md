> **ID:** `Wave 53.1` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2026
> **Target / Source:** [Guillaume Chapuy, OWR 2026, Problem 4 (pp. 145–146; DOI:10.4171/OWR/2026/2)](https://doi.org/10.4171/OWR/2026/2)
> **Verification Status:** ✅ Ranked claim checked in Lean 4 · [exact scope and replay](../../../formalization/SCOPES.md)
> **Scope & Prior-Work Credit:** Exact finite inclusion–exclusion expression (a sum over set partitions of trajectory positions, not a closed form, recurrence or functional equation) for every nonempty two-letter word in Chapuy OWR 2026 Problem 4. The same reduction, with the joint cycle-count polynomial, is in He (Zenodo, 3 Dec 2026); closed forms for singleton-letter words incl. AB are Ferudun (Zenodo, Oct 2026); total variation unclaimed.
> **Independent overlapping work.** This result was also obtained independently by Zixuan He ([Zenodo 10.5281/zenodo.24797658](https://doi.org/10.5281/zenodo.24797658)) as part of a large-scale rapid publication campaign preceding the public release of this collection. The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication. The accompanying Lean 4 formalization is original to this project.
> **Epistemic Status:** AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened and kernel-checked in Lean 4. Peer review remains open.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-53-1.md)

---

# 53.01 | Counting word-trees for arbitrary words

**Original source and scope.** Guillaume Chapuy, Problem 4, pp. 145–146 of
[Oberwolfach Report 2/2026](https://doi.org/10.4171/OWR/2026/2), asks for a
formula, recurrence, or functional equation for exact enumeration. This answers
that clause for every nonempty two-letter word in the form of a finite
inclusion–exclusion expression (its number of terms grows faster than exponentially
in $`n`$), not the separate total-variation question. Chapuy composes right to left,
$`w=w_1\circ\cdots\circ w_k`$, and calls $`(a,b)`$ a $`W`$-tree when $`w`$ has exactly one
cyclic point; below, $`T_W(n)`$ is the number of such pairs with $`F`$ following the
letters of $`W`$ left to right, so Chapuy's count for $`W`$ is $`T`$ of the reversed word. Prior exact AB and singleton-letter results:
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

## Prior work and what is new

- **Source.** G. Chapuy, *Counting w-trees*, Problem 4 in Oberwolfach Report 2/2026
  (Enumerative Combinatorics), pp. 145–146: asks for an exact formula, recurrence or
  functional equation, "even for the simplest word $`W=AB`$". The objects come from
  Chapuy–Perarnau, *Short synchronizing words for random automata*,
  [arXiv:2207.14108](https://arxiv.org/abs/2207.14108), which gives the asymptotic count
  $`\sim k\,n^{2n-1}`$ for primitive $`W`$ and calls exact enumeration "puzzling".
- **Ferudun**, *Exact enumeration of word trees with a singleton letter*,
  [Zenodo 23678591](https://doi.org/10.5281/zenodo.23678591) (27 Oct 2026, unrefereed,
  AI-assisted): closed forms when one letter occurs once, e.g.
  $`T_{AB}(n)=(2n-1)n^{2n-2}`$ and $`T_{AAB}(n)=(3n^3-3n^2-n+2)n^{2n-4}`$ (the replay agrees).
- **He**, *Exact enumeration of Chapuy's w-trees for arbitrary words*,
  [Zenodo 24797658](https://zenodo.org/records/24797658) (3 Dec 2026, unrefereed): the
  same reduction — inclusion–exclusion over marked cycles, one trajectory per marked
  point revealed with a shared transition table, fresh symbols counted by a falling
  factorial, free entries by $`n^{2n-e}`$, coefficients reusable across $`n`$ — and the same
  joint cycle-count polynomial as the companion formula below.
- **Method.** Joint exposure of trajectories with a shared transition table is the
  technique of Chapuy–Perarnau, *Composition of random functions and word
  reconstruction*, [arXiv:2603.28936](https://arxiv.org/abs/2603.28936), §6.1, Lemma 37
  (for fixed short cycles); signed inclusion–exclusion over cycles is classical.
- **What this writeup adds.** A correct, self-contained exposition of the arbitrary-word
  reduction; the statement itself is in He (2026), whose time relation to this entry is
  not recorded in this repository. No closed form, recurrence or functional equation
  beyond Ferudun's cases is given.

## Replays and limits

`checks/word_trees.py` grows the canonical partition along the chains. At an
unset transition it chooses an existing label block or the next new block.
Restricted growth gives each equality partition once; the falling factorial
restores the labels. For eight words it agrees with independent direct pair
enumeration through $`n=4`$, and two words with both letters repeated agree with
a separate literal C++ replay at $`n=5`$ (that C++ replay is not bundled in this
repository; only the Python check below can be rerun). The formula also returns, at $`n=6`$,
1,053,855,936 for AABB and 1,167,146,496 for AABAB. For AB it matches the known
$`(2n-1)n^{2n-2}`$, obtained by orienting a spanning tree of the complete
bipartite $`K_{n,n}`$ toward one of its $`2n-1`$ undirected edges and making that
edge a directed two-cycle. The general formula need not be competitive with
prior closed forms for particular words, or even with brute force for some
inputs. Its content is the general structural, reusable partition reduction,
not a new complexity bound.

## Reproducibility

SANITY-ONLY (the proof is a counting argument). From the repository root:
`python3 results/enumerative-combinatorics/wave-53-1-chapuy-word-trees/checks/word_trees.py`
(standard library only; about 5–25 s). It compares the formula with brute-force enumeration
of all pairs $`(A,B)`$ for $`n\le4`$ and eight words, checks $`T_{AB}(n)=(2n-1)n^{2n-2}`$, and
prints the formula's values at $`n=5,6`$ for AABB and AABAB; the last line is
`6 {'AABB': 1053855936, 'AABAB': 1167146496}`.
