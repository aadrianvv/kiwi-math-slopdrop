> **ID:** `Wave 41.4` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2006
> **Target / Source:** [Stankova, Electron. J. Combin. 14 (2007) #R56 (arXiv:math/0609644, 2006), §6.3 Conjecture 1](https://arxiv.org/abs/math/0609644)
> **Verification Status:** ✅ Lean 4 checked. The stated Stankova 213→123 confluence conjecture is checked in Lean, including the finite certificate. [Exact Lean scope and strict replay](../../../formalization/WAVE41-4-SCOPE.md).
> **Scope & Prior-Work Credit:** Proves Stankova's Conjecture 1 (unique terminal form under (213)→(123) moves on every Young-diagram transversal) by termination + Newman's lemma + local-fork reduction; the inequality |S_Y(213)| ≤ |S_Y(123)| and the injection ψ are Stankova's. In Lean, disjoint witness pairs commute algebraically and all 126 remaining non-disjoint size-five floor rows are independently kernel-checked, covering the at-most-six-dots reduction.
> **Lean 4:** [`wave41_4_ranked_closure`](../../../formalization/KiwiLean/Wave41_4Closure.lean) proves the arbitrary-order unique-terminal statement. The [strict three-module cold replay](../../../formalization/replays/check-wave41-4-cold.sh) passed with nine allowed-axiom reports; every large finite row uses `decide +kernel`.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed; the complete ranked statement is Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-41-4.md)

---

# The 213-to-123 rewrite on Young-diagram transversals is confluent

**Theorem.** For every Young diagram and every transversal, all maximal sequences of (213)→(123) moves terminate at the same (213)-avoiding transversal. This proves [Stankova's Conjecture 1, §6.3](https://arxiv.org/pdf/math/0609644#page=24) (arXiv v1 p. 24; Electron. J. Combin. 14 (2007) #R56, p. 28). It yields her proposed canonical surjection from (123)-avoiders onto (213)-avoiders. The proof reduces arbitrary diagrams, without an order cutoff, to a finite local certificate of two overlapping witnessed moves on at most six dots.

## Statement and conventions (Stankova's)

Following Stankova (Definitions 2 and 5 and §3.5 of the paper above), matrices are coordinatized from the *bottom-left* corner, while a Young diagram $`Y`$ is justified at its *top-left* corner (English convention: its rows weakly shorten from top to bottom). $`Y`$ is *proper* if it has as many rows as columns, say $`n`$, and contains the south-west to north-east diagonal; this is exactly the condition for $`Y`$ to have a transversal. A *transversal* $`T\in S_Y`$ is a set of $`n`$ cells of $`Y`$, one in each row and each column; reading the rows of its cells from left to right gives a permutation $`p\in S_n`$. A set of $`k`$ dots of $`T`$ *forms a pattern* $`\tau\in S_k`$ *in* $`Y`$ if their relative order is $`\tau`$ and every cell where a column through one of the dots meets a row through one of the dots lies in $`Y`$ (Stankova, Definition 5); because $`Y`$ is top-left justified this is equivalent to the single cell (column of the rightmost dot, row of the lowest dot) lying in $`Y`$. A *(213)→(123) move* takes a (213)-pattern $`(\alpha\beta\gamma)`$ in $`Y`$ and exchanges the rows of $`\alpha`$ and $`\beta`$, producing the (123)-pattern $`(\beta\alpha\gamma)`$ in the same $`3\times3`$ box (Stankova, §3.5). A transversal admits no move exactly when it lies in $`S_Y(213)`$.

**Conjecture 1 (Stankova, §6.3, verbatim).** *Starting with a transversal $`T\in S_Y`$, all sequences of (213)→(123) moves terminate in the same transversal $`T'\in S_Y(213)`$.*

The theorem above asserts exactly this, for every proper Young diagram $`Y`$ of every size $`n`$ and every $`T\in S_Y`$.

## Coordinates and termination

Number columns from left to right and rows from bottom to top. In an n by n bounding square, the allowed cells in column i have values f_i,f_i+1,…,n, with f_1≤⋯≤f_n (this is the top-left-justified diagram above; it is proper iff f_i≤i for all i). A transversal is a permutation p with p_i≥f_i. Given columns i<j<k, the move swaps p_i and p_j when f_k≤p_j<p_i<p_k. Indeed the pattern condition is p_j<p_i<p_k, and the bottom-right corner (k,p_j) is the smallest admissibility test for the full selected rectangle. Swapping the two values stays on the board. The number of inversions drops by one plus twice the number of intermediate positions with value strictly between the two swapped values, hence all reduction sequences terminate.

## The six-dot local test suffices at every order

Consider any local fork: two legal moves from the same p with distinct results q≠r. Fix one witnessing triple for each. Let X be the union of their columns and retain just those columns and the rows occupied by their p-entries; retain every cell at their intersections. Restricting and then relabeling these rows and columns in order gives a Young diagram with a genuine transversal on |X|≤6 dots. The lower floors remain nondecreasing (deleting rows and columns of a top-left-justified diagram leaves a top-left-justified diagram), and the diagram is proper because it carries the transversal p restricted to X. Moreover |X|≥4: if |X|=3 the two triples coincide and give the same move. All columns and values used by either fork move stay in the restricted diagram, and both moves remain legal. Conversely any move in this smaller diagram lifts to the original by touching just those columns, keeping every column outside X fixed; the set of rows occupied by X never changes. For its witnessing triple, the bottom-right cell is present in the smaller diagram if and only if the corresponding original cell is present; its presence guarantees the whole containing rectangle in the original diagram. Therefore a join in the smaller diagram (a transversal reachable from both children) is a join for the original fork.

Hence **local confluence on all diagrams follows from confluence on the finitely many proper Young diagrams with 4, 5 or 6 columns**: if every transversal of such a small diagram has a unique terminal form, then the two children of the restricted fork, whose terminal forms all lie among the terminal forms of the restricted p, reach that common terminal transversal, which is a join. This finite statement is check 1 below; it is **theorem-critical**. Together with termination, Newman's lemma (M. H. A. Newman, Ann. of Math. 43 (1942) 223–243: a terminating, locally confluent rewriting relation is confluent) gives the theorem; the direct induction is spelled out after the table.

It is enough to check just the *smallest* shape supporting two given witnessing triples and the current dots. To obtain it, start from f_i≤p_i at every dot, add f_k≤p_j for each witnessing triple i<j<k, then apply all suffix minima to these upper bounds on f. This gives the pointwise largest floor vector satisfying every requirement, i.e. the smallest board. Every move in it works in any larger board on the same row/column coordinates. If both triples swap the same pair there is no fork.

## Reproducible finite certificate

The [checker](checks/stankova-confluence.py) performs two independent checks, both over tiny objects:

1. Generate every nondecreasing floor vector f_i≤i in sizes 1 through 6. This bound is necessary for a transversal: otherwise the n−i+1 columns i through n have all their dots above row i, of which there are only n−i. For every admitted permutation, recursively enumerate terminal states using the move predicate f_k≤p_j<p_i<p_k. Assert exactly one terminal state for each.
2. Independently enumerate just unordered pairs of witnessing triples whose union is the full (compressed) set of columns. Construct the smallest board for each pair and use a suffix-limit move generator, then breadth-first reachability from both children. All distinct-child forks join. The join radius below is the maximum over forks of the smaller possible maximum of the two join lengths.

| Dots | Shapes | Transversals on all shapes | Distinct-child forks on all shapes | Distinct-child forks on minimal witness boards | Max join radius on minimal boards |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 0 | 0 | 0 |
| 2 | 2 | 3 | 0 | 0 | 0 |
| 3 | 5 | 15 | 0 | 0 | 0 |
| 4 | 14 | 105 | 5 | 5 | 2 |
| 5 | 42 | 945 | 250 | 57 | 2 |
| 6 | 132 | 10395 | 9107 | 200 | 1 |

Thus every local fork in an arbitrary diagram joins, in fact in at most two further moves from each child. By termination, uniqueness of the terminal form follows by strong induction on inversions: child states have unique terminal forms by induction, and any join shows that two child states have the same terminal form. A state with no children is exactly a (213)-avoider.

Finally each (213)-avoider has a preimage among (123)-avoiders: follow reverse moves until no (123) remains (the inversion count strictly increases and is bounded), then reverse that chain. Confluence makes every forward reduction from the resulting (123)-avoider terminate at the prescribed (213)-avoider. Stankova noted this consequence conditional on Conjecture 1; her explicit injection in the opposite direction and the shape-Wilf inequality are already known, not new contributions here.

## Prior work and what is new

This is the author's exact all-transversal, all-diagram Conjecture 1, not the previously established shape-Wilf inequality or a fixed choice of moves. The certificate is finite because the proof shows why *every* fork lives on at most six dots, not because testing boards up to size six would otherwise imply the theorem. Searches by title, Conjecture 1, move pair, arXiv identifier, author and terminal/confluence terminology, including public proof-agent repositories, did not locate an answer. Claesson's related pattern-rewriting work ([arXiv:2012.15309](https://arxiv.org/abs/2012.15309)) treats rewriting of consecutive factors of full permutations and does not give this shape-transversal result. Priority is provisional.

Credit for the ingredients that are not new: the definitions, the termination remark (each move lowers the inversion number), Conjecture 1 itself, the consequence "Conjecture 1 ⇒ ξ is surjective", the injection ψ : S_Y(213) → S_Y(123) and the inequality |S_Y(213)| ≤ |S_Y(123)| are all in Stankova's paper (§§3.5, 6.3–6.6, Theorem 1); the 312→321 non-uniqueness example 31524 ↦ 31542, 32514 is her Figure 13 / proof of Proposition 3. The reduction "terminating + locally confluent ⇒ confluent" is Newman's lemma (1942), and restricting a fork to the union of its two redexes is the standard critical-pair method of rewriting theory. What this writeup adds is the observation that restricting a fork to its ≤6 witness columns and rows is again a fork on a proper Young diagram, which makes the conjecture equivalent to a finite computation, and that computation. The verification campaign repeated the literature search in December 2026 (arXiv listings for "shape-Wilf" through 2026-12, Vatter's 2026 problem survey arXiv:2602.16355v4 and its update section, web search); no earlier proof or disproof of Conjecture 1 was found. A comparison against public proof-agent repositories could not be repeated from the campaign environment.

## Reproducibility

`computation_role: THEOREM-CRITICAL` for check 1 of [`checks/stankova-confluence.py`](checks/stankova-confluence.py) (unique terminal form on every proper Young diagram with at most 6 columns); check 2 (minimal witness boards, join radius) and the companion classification are not needed for the main theorem. An independent re-implementation that tests pattern containment by the full Definition 5 grid condition rather than the corner shortcut is [`checks/independent-grid-check.py`](checks/independent-grid-check.py). Commands, runtimes and expected output: [`checks/REPLAY.md`](checks/REPLAY.md).

## Companion: classification of all directed length-three rules

The same critical-pair argument applies to any fixed pair of distinct patterns σ and τ of the same length k. A σ→τ move replaces just its selected entries on the same admissible rectangle, and always moves the whole permutation strictly in one direction in lexicographic order (the direction is determined by the order of σ and τ). Thus it terminates. A fork reduces to the two witness sets, at most 2k columns, and joinability is monotone under enlarging the board. The zero-input finite decision procedure: enumerate the two witness sets, their compatible union permutations, and test joining on the smallest board allowing the two moves; failing examples are themselves counterexamples. This addresses the universal-terminal-form version of the broader question at the end of §6.6; it is not a classification of all possible restricted-domain maps or of arbitrary sets of move rules, which may not terminate.

For length three there are 30 distinct directed rules. [The companion checker](checks/young-pattern-rewrite-classification.py) shows exactly five are universally confluent on Young diagrams:

```math
132\to 123;\quad 213\to 123;\quad 231\to 321;\quad 321\to 231;\quad 321\to 312.
```

It tests source and target by relative ranks on the selected triple and checks all joins by lex-order-terminating memoization. For each of the 25 other rules it emits a board, an initial permutation, the two fork children and their disjoint terminal sets. Twenty-four fail already on four dots; the remaining rule (312→321) fails on the five-dot board with floors (1,1,1,1,2), from 31524 to terminals 32514 and 31542 (this specific nonuniqueness appears in Stankova's discussion and is not new). This is a companion classification from the same argument, not another credited solve.
