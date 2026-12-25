---
id: Wave 32.6
rank: 1769
path: results/graphs-and-algorithms/wave-32-6-deaett-hall-steiner-psd-zero-forcing/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NO-EARLIER-MATCH — Deaett–Hall (Discrete Math. 2017, arXiv:1708.07741) Q5.1 and Table 5.1; tw ≤ Z+ from Barioli et al. (JGT 2013)
replay: formalization/replays/check-wave32-6-steiner-psd.sh — strict ten-module cold replay, 10 allowed-axiom reports
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none — the Lean closure proves the haven lower bound and explicit decomposition directly, without the external tw(G) ≤ Z+(G) inequality
summary: The haven of order v−1 and the explicit PSD forcing set of v−2 points are correct, giving tw = Z+ = v−2 for every STS incidence graph and answering Deaett–Hall Question 5.1; definitions, citations and a sanity check were added.
---

## 1. Statement reviewed

For every Steiner triple system on $`v\ge3`$ points with incidence graph $`G`$
(points and blocks, bipartite), $`\mathrm{tw}(G)=Z_+(G)=v-2`$. In particular
Deaett–Hall Question 5.1 ("Does $`Z_+(G)=v-2`$ whenever $`G`$ is the incidence
graph of an STS of order $`v`$?", arXiv:1708.07741 §5) has answer yes.

## 2. Proof read

- *Haven ⇒ treewidth.* Orientation of decomposition edges toward the side
  containing $`\beta(\text{adhesion})`$; sink argument. Checked: adhesions have
  size $`<k`$; $`\beta(B)`$ lies in one branch; monotonicity forces the branch edge
  to point away. Single-node decompositions handled since $`\beta(B)\ne\varnothing`$
  forces a branch. OK.
- *Counting.* A split $`A\cup B`$ of surviving points with no connecting
  component forces deletion of the block of every crossing pair; a block covers
  $`\le2`$ crossing pairs; $`|A||B|/2\ge|A|+|B|-2\iff(|A|-2)(|B|-2)\ge0`$. OK.
- *$`|S|\le v-3`$:* $`h\le t-3`$, $`t\ge3`$; $`t=3`$ gives $`h=0`$ and one component;
  $`t\ge4`$ excludes every split with both sides $`\ge2`$, so a unique component
  carries $`\ge t-1\ge2`$ points. Monotonicity: $`\beta(S)`$ has $`\ge2`$ points, its
  component in $`G-S'`$ has $`\ge2`$ points, and $`\beta(S')`$ misses at most one. OK.
- *$`|S|=v-2`$:* $`h=t-2`$. Non-exceptional choice: same argument. Exceptional:
  $`\binom t2\le3(t-2)\iff(t-3)(t-4)\le0`$; $`t=4`$ impossible (two triples in a
  4-set share a pair); $`t=3`$: restoring the deleted block or any deleted point
  merges the three points (the restored point's three pair-blocks are intact
  because the only deleted block is the triple itself); nesting for smaller
  $`S'`$ by transitivity. OK.
- *Upper bound.* All points but $`x,y`$ blue; blocks avoiding $`x,y`$ are isolated
  white vertices; $`z\to B`$ (only white neighbour of $`z`$ in the $`x,y`$ component);
  then $`x`$- and $`y`$-components separate; each other block through $`x`$ is forced
  by one of its blue points by pair uniqueness; finally $`B`$ forces $`x`$ and $`y`$
  in their separate components. Checked against the PSD colour-change rule. OK.
- Combination $`v-2\le\mathrm{tw}\le Z_+\le v-2`$: OK.

## 3. Edge cases and hypotheses

$`v=3`$ ($`G=K_{1,3}`$, tw $`=Z_+=1`$): both halves work. $`|S|=0`$ and $`S`$
consisting only of blocks ($`t=v`$): covered by the $`|S|\le v-3`$ branch. Blocks
with all points deleted become isolated components and never carry points; the
selection rule only uses point counts. Order requirement of a haven ($`|V|>k-1`$)
holds.

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| Deaett–Hall, arXiv:1708.07741, §5, Question 5.1, Table 5.1 | the question; values for $`v\le15`$ | opened and read (PDF) |
| Barioli et al., *Parameters related to tree-width, zero forcing, and maximum nullity of a graph*, JGT 72 (2013) 146–177 | $`\mathrm{tw}(G)\le Z_+(G)`$ | could not access (paywall; institutional mirror unreachable); inequality known to me and consistent with secondary sources; theorem number NOT verified. For $`v=7,9`$ the bundled exhaustive check establishes $`Z_+=v-2`$ without it |
| Seymour–Thomas, JCTB 58 (1993) | haven terminology | not needed: the used direction is proved in the file |
| Barioli et al., LAA 433 (2010) | definition of PSD forcing (added) | standard definition; not opened |

## 5. Prior work

Queries: arXiv search `ti:"positive semidefinite zero forcing"`; web searches for
Z+ and treewidth inequality wording; grep of arXiv:1311.7672, 1407.7017,
1807.09404 and the NSF-hosted "Zero-forcing, treewidth, and graph coloring" for
treewidth/Steiner statements. No general answer to Question 5.1 found; the
source states the question open after computing $`v\le15`$. Classification
NO-EARLIER-MATCH (negative search result).

## 6. Reproducibility

Pure proof. Added `checks/sanity_sts_psd_haven.py` (SANITY-ONLY, standard library)
and `checks/REPLAY.md`. Command from the repository root:
`python3 results/graphs-and-algorithms/wave-32-6-deaett-hall-steiner-psd-zero-forcing/checks/sanity_sts_psd_haven.py`
— PASS in about 25 s. It (1) checks the forcing set for every omitted pair on
seeded random STS of orders 7, 9, 13, 15, 19, 21 (Stinson hill-climbing,
validated as STS); (2) exhaustively shows no set of $`\le v-3`$ vertices is PSD
forcing for $`v=7,9`$ (1471 and 82160 sets); (3) verifies the haven rule and its
one-step monotonicity on all 3473 / 198440 sets $`|S|\le v-2`$ for $`v=7,9`$ (all
admissible choices at $`|S|=v-2`$) and on 4000 random sets for $`v=13,15`$.

## 7. Changes made

- `c562b58` [Wave 32.6] Add SANITY-ONLY replay of the forcing set and haven
- `4b63d58` [Wave 32.6] Add definitions, full citation and prior-work section
- (this report) [Wave 32.6] Add first-read review report

## 8. Open gaps and coordinator requests

No gaps. The theorem number for $`\mathrm{tw}\le Z_+`$ in Barioli et al. (2013)
should be filled in by someone with access (a second reader may add it).
Status changed ⬜→⚙️. Requested shared-file updates:
- `catalog.tsv` row Wave 32.6: `status` `⚙️`, `has_checks` `⚙️`.
- README / RANKING rows showing the status icon for Wave 32.6: ⬜ → ⚙️.
Scope/credit text in `catalog.tsv` is accurate. The current `integration/ranking.tsv` assigns rank 1769.

## Ranked-closure campaign audit (2026-12-25)

Re-checked the actual forcing and decomposition definitions. `psdNumber` minimizes over genuine legal
PSD forcing sequences, and `HasFiniteTreewidth` includes both an attaining decomposition and a lower
bound for every actual tree decomposition. The haven and bag proofs are local; the external
`tw ≤ Z+` inequality is not a premise. The existing treewidth theorem is universe-polymorphic over a
common point/block universe, which the new closure states explicitly.

Added `Wave32_6Closure.lean` with `wave32_6_ranked_closure`. The strict ten-module cold replay checks
source hashes, uses warnings as errors and `--error=hasSorry`, and gives 10 reports containing only
`propext`, `Classical.choice`, and `Quot.sound`.
