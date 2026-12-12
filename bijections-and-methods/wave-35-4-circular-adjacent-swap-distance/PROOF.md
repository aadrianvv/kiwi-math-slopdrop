> **ID:** `Wave 35.4` · **Category:** Requested Proof, Bijection or Algorithm
> **Field:** Permutations, words and enumeration · **Source Year:** 2018
> **Target / Source:** [MathOverflow 290208](https://mathoverflow.net/q/290208)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/circular_swap_distance.py`](checks/circular_swap_distance.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Answers MO 290208 (Riazanov, 2018): proves the asker's shortest-arc rule and gives an O(n log n) exact distance, with free rotation and with fixed target. The cost is FindStat St001078 (Rubey, 2018); polynomial-time solvability and the width-n characterization of optimal displacements are Jerrum (1985); the affine inversion formula is Shi's; diameters are van Zuylen et al. (fixed target) and Adin–Alon–Roichman (free rotation).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-35-4.md)

---

# Exact minimum cyclic-swap distance in near-linear time

**Theorem.** For a permutation $`p`$ of $`0,\ldots,n-1`$, the numerical
minimum number of adjacent swaps on a cycle to sort $`p`$ can be computed
in $`O(n\log n)`$ time and $`O(n)`$ storage on a word RAM. This holds both
for a specified terminal arrangement and when a final rotation is free.
The time bound is for the distance, not for printing a potentially
quadratic-length swap sequence.

The free-rotation case is the cost in
[Riazanov's 2018 MathOverflow question](https://mathoverflow.net/questions/290208)
(minimum number of factors σ = (1 2) in a factorization of π ∈ S_n into σ and ρ = (1 2 … n);
the asker also proposes the shortest-arc algorithm proved below and asks "Is this problem
well-known?"; the question has no answer, and a comment of M. Rubey records the cost as
[FindStat St001078](https://www.findstat.org/StatisticsDatabase/St001078/), with GAP/Sage code):
conjugating the paid transposition by the free long cycle gives every
cyclically adjacent transposition; moving the free rotations to one end
leaves exactly a free terminal rotation. Polynomial solvability and
affine inversion methods are prior work. The candidate contributions are a proof of the specific shortest-arc
method, the near-linear complexity bound, and the histogram formula for
simultaneous treatment of all rotations; the cost itself was known.

## Displacements and a one-dimensional sweep

Write $`r_i=(p(i)-i)\bmod n`$, using residues $`0,\ldots,n-1`$. Given
integer lifts $`x_i\equiv r_i\pmod n`$, the mean $`a=n^{-1}\sum_i x_i`$
is an integer, since $`p`$ is a permutation. If the lifts represent
actual optimal displacements up to an additive constant, normalize
by subtracting $`a`$. The destinations $`F_i-a`$, where $`F_i=i+x_i`$,
are then congruent to $`p(i)-a`$: this is a permitted destination
when rotations are free, and for fixed destinations requires $`a=0\bmod n`$.
The distance for this lift is

```math
L(F)=\sum_{0\le i<j<n}\left|\left\lfloor
\frac{F_j-F_i}{n}\right\rfloor\right|.
```

Here is the use of classical results (the displayed formula is Shi's length formula for affine permutations; see A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, GTM 231, Springer 2005, §8.3). For a fixed normalized lift
$`F_i-a`$, extend periodically by $`F_{i+n}=F_i+n`$. For each pair
$`i<j`$, the classes of initially ordered copies of the two tokens that
must reverse their order are counted by the displayed floor in absolute
value. Each adjacent swap changes the affine inversion count by one:
only the swapped adjacent order changes on the line, modulo period
translation. Repeatedly swapping an adjacent descent gives exactly that
many swaps. With no descent, the periodically increasing bijection of
the integers is a translation, and zero net displacement forces identity.
For the reverse viewpoint one can transform identity to the prescribed
destinations and reverse the swaps. The width necessity in Jerrum's
theorem (Corollary 3.7 and Theorem 3.9 of the
[1985 article](https://doi.org/10.1016/0304-3975(85)90047-7), also Theorem
4 of the [van Zuylen et al. preprint](https://arxiv.org/pdf/1402.4867))
gives an optimum with $`\max x_i-\min x_i\le n`$.

Modulo adding a common multiple of $`n`$, every lift of width at most $`n`$
corresponds to a cut $`c\in\{0,\ldots,n-1\}`$. In the sweep, start with
$`x_i=r_i`$. In increasing order of $`c`$, raise by $`n`$ all the indices
whose residue equals $`c`$. Just before raising a group, all lifts are
in $`[c,c+n)`$, and allowing any subset of the group to rise gives
exactly the possible choices on the two endpoints of $`[c,c+n]`$.
This covers all width-$`n`$ lifts, including ties. Normalization changes
no differences entering the inversion formula.

## A histogram formula for every shift

Initially the ordinary inversions of $`F_i=i+r_i`$ contribute one per
pair. There is also one per pair with $`F_j>F_i+n`$. Here $`j>i`$ is automatic
from the width bound, so the second contribution can be counted by
ordinary range queries on the multiset of $`F_j`$. These two passes use a
Fenwick tree on integer coordinates in $`[0,2n)`$. From this initial score,
the remaining sweep is linear time and depends only on the histogram of
$`r_i`$.

Just before processing the group $`I=\{i:r_i=c\}`$ of size $`k`$, denote the
current mean by $`a`$. Let $`B`$ be the number of $`F_j`$ in $`[c+n,c+2n)`$.
All $`F_j`$ are in $`[c,c+2n)`$ with one in each residue. Replacing the $`B`$
upper representatives by their lower representatives changes the sum
by $`Bn`$, giving

```math
\sum_j F_j = nc+\tfrac12 n(n-1)+Bn.
```

But also $`\sum_j F_j=\tfrac12 n(n-1)+na`$, so $`B=a-c`$.

For $`i\in I`$, write $`\ell_i,u_i`$ for the numbers of out-of-group indices
before and after it. If only $`i`$ rises, its change in contribution against
out-of-group indices is

```math
w_i=2\#\{j\notin I:F_j<F_i\}-\ell_i+u_i
-2\#\{j\notin I:F_j>F_i+n\}.
```

Indeed, for $`j<i`$ the net change is $`+1`$ when $`F_j<F_i`$ and $`-1`$
otherwise. For $`j>i`$ it is $`-1`$ when $`F_j>F_i+n`$ and $`+1`$ otherwise.
The comparisons $`F_j<F_i`$ and $`F_j>F_i+n`$ imply the respective
index inequalities because the current lift window is $`[c,c+n)`$.
Equality cannot occur for distinct indices, as their $`F`$ residues
are the distinct values of $`p`$.

The lower representatives strictly before $`c+i=F_i`$ consist of one
point at each of the $`i`$ residues $`c,\ldots,c+i-1`$. The upper
representatives not strictly after $`F_i+n`$ account for all those
same residues that were not lower representatives in the original
list. There is no upper representative at $`F_i+n`$ itself. Thus the
difference between the two range counts, *including* group members,
is $`i-B`$. Removing the group reduces that difference by the number
of tied indices before $`i`$, leaving exactly $`\ell_i-B`$. Consequently
$`w_i=n-k-2(a-c)`$, independent of $`i`$.

A within-group pair contributes zero if both or neither rise and one
if exactly one rises. If $`t`$ group indices rise, the total change is
therefore exactly

```math
t[n-2(a-c)-t].
```

For free rotations the minimum is at $`t=0`$ or $`t=k`$ by strict concavity,
so compare scores only before and after each group. For fixed
destinations, if the initial mean is $`q`$, require exactly $`(-q)\bmod n`$
raised indices over the entire sweep. The one partial group, if any,
is scored by the same quadratic; any subset of that size works.
The equivalent extra choice when $`q=0`$ raises every index and changes
no difference. Group updates and finding the minimizing score take
$`O(n)`$ after the $`O(n\log n)`$ initialization.

## The proposed shortest-arc rule is correct when rotations are free

In the free-rotation case, choose a minimizing sweep endpoint, so that
no residue is split and the lifted width is strictly less than $`n`$.
Write $`m=\min_i x_i`$, $`M=\max_i x_i`$ and let $`k_m,k_M`$ be their
multiplicities. At an optimum, raising every minimum lift by $`n`$
must not improve the score. Apply the update with $`c=m`$, obtaining
$`a-m\le (n-k_m)/2`$. Similarly, imagine the state before raising
the $`k_M`$ maximal lifts: it lowers those lifts by $`n`$, has cut
$`c=M-n`$, and mean $`a-k_M`$. Its move up to the optimum must not
increase the score. This gives $`M-a\le (n-k_M)/2`$. Both inequalities
also hold in the constant-lift case, with both sides zero.

In particular, $`|x_i-a|<n/2`$ for every $`i`$. They are the unique shortest
clockwise/counterclockwise trajectories for this optimal rotation,
and their affine inversion count is exactly the number of required
swaps. This proves the shortest-arc idea in the original post. When producing a swap sequence for the candidate rotation, either
require zero total displacement or normalize by subtracting the
integer mean and report the resulting rotation. Subtracting the mean
changes no inversion count, so even the scores of unnormalized
candidates cannot undercut the true free-rotation optimum. For even
$`n`$ no half-turn tie is needed at an optimum. The histogram
algorithm resolves the minimization directly and does not have to
enumerate trajectories for individual rotations.

## Prior work and what is new

Jerrum already solved the fixed-target problem in polynomial time.
[Nozaki–Wasa–Yamanaka](https://arxiv.org/abs/2405.16408) report quadratic
preprocessing using Jerrum and study enumerating and reconfiguring
optimal displacements and optimal swap sequences. Their objectives
differ from measuring distance faster. [Adin–Alon–Roichman](https://arxiv.org/abs/2502.14398)
study the diameter with free rotations; their diameter theorem is not
a speed bound for individual distances. [CayleyPy-4, §6.1](https://arxiv.org/html/2603.22195)
addresses a geometric distance on binary words with repeated tokens;
that is not the distinct-token algorithm here. No matching $`O(n\log n)`$
both-versions implementation or proof was located in the targeted
literature and public formalization searches. This is a bounded search,
not a priority certification.

Additional credits (verification campaign). The cost function is FindStat St001078 (created by M. Rubey on 8 Jan 2018 from this question; St001076 is the fixed-target length). [Jerrum's article](https://doi.org/10.1016/0304-3975(85)90047-7) is M. R. Jerrum, *The complexity of finding minimum-length generator sequences*, Theoret. Comput. Sci. 36 (1985) 265–289; the width condition used above is Theorem 4 of van Zuylen–Bieron–Schalekamp–Yu, arXiv:1402.4867, which summarizes Jerrum's Corollary 3.7 and Theorem 3.9, and which proves the fixed-target diameter ⌊n²/4⌋. Nozaki–Wasa–Yamanaka state that the fixed-target optimum "can be computed in O(n²) time" by Jerrum's method. What this file adds: the proof of Riazanov's shortest-arc rule (at a free-rotation optimum every displacement is strictly within n/2 of the rotation), the constant per-index update w_i = n − k − 2(a − c) that makes all cuts scorable from one O(n log n) initialization, and hence O(n log n) time for both versions. Searches (see the review report) found no earlier O(n log n) algorithm; this is a negative search result.

## Reproducibility

Computation role: **SANITY-ONLY** — the proof above is complete without computation; the script tests it.

`python3 checks/circular_swap_distance.py` (standard library only; about 2.5 s on one core) runs exhaustive BFS on rotation classes for 3 ≤ n ≤ 9 and on fixed-target permutations for 3 ≤ n ≤ 8, compares the histogram algorithm with brute-force minimization over all width-n lifts on 640 random permutations with 3 ≤ n ≤ 34 (seed 471), and checks the shortest-arc rule on every rotation class with n ≤ 9. Expected last two lines: `46232 exhaustive rotation classes, 46230 fixed-target permutations, and 640 random direct sweep comparisons passed.` and `Explicit tie-free shortest-arc method agrees on all 46232 rotation classes.` The brute-force comparison assumes Jerrum's width bound, so for n ≥ 10 it tests the sweep, not the reduction.

The replay compares all 46,232 rotation classes through $`n=9`$ and
46,230 fixed-target permutations through $`n=8`$ with exact BFS; it also
compares 640 random larger instances with direct evaluation of the
candidate lifts, without any Fenwick calculations. A direct shortest-arc implementation
was also checked against every rotation class through $`n=9`$.
