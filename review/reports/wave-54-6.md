---
id: Wave 54.6
rank: 32
path: results/graphs-and-algorithms/wave-54-6-convex-grabbing-greedy/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NO-EARLIER-MATCH — Dvořák–Nicholson arXiv:2106.11247 §5 (conjectures, Prop. 25 equivalence); no earlier proof found
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The persistent-legal-move value inequality is correct and proves Dvořák–Nicholson's Greedy-move and Strong greedy-move conjectures; only statement/credit exposition and a brute-force sanity check were added.
---

## 1. Statement reviewed

Cake $`C`$: finite set of points in general position in the plane with weights
$`w\in\{0,1\}`$ (red/green). Players alternately remove a point of
$`\mathrm{Ex}(C)=\{c: c\notin\mathrm{conv}(C\setminus c)\}`$; score = total weight taken.
Claim: in every position $`S`$ with $`\mathrm{Ex}(S)\cap R(S)\ne\varnothing`$, every
move taking an exposed red point attains the minimax value (Conjecture 23,
which trivially implies Conjecture 22). General form: in any finite game where
(i) every nonempty position has a legal move and (ii) for distinct legal
$`u,v`$, each stays legal after removal of the other, with rewards bounded by
$`M`$, every legal $`u`$ satisfies $`w(u)\le F(S)+F(S-u)\le 2M-w(u)`$, so a legal
move of weight $`M`$ is optimal.

## 2. Proof read

- Minimax recursion for the score difference $`F`$: OK (difference and own
  total are affinely related since the total of the remaining weights is fixed).
- Lower inequality: term $`u`$ in the max. OK.
- Upper inequality, induction on $`|S|`$, optimal $`v`$: case $`v=u`$ uses
  $`w(u)\le M`$; case $`v\ne u`$: $`F(S-v)\ge w(u)-F(S-u-v)`$ (persistence: $`u`$ legal
  at $`S-v`$) and induction at $`S-u`$ with move $`v`$ (persistence: $`v`$ legal at
  $`S-u`$). Recomputed the chain of three lines: OK. Base case singleton: OK.
- Equality when $`w(u)=M`$ gives optimality: OK.
- Persistence for convex hulls: $`u\notin\mathrm{conv}(S\setminus u)\Rightarrow
  u\notin\mathrm{conv}(S\setminus\{u,v\})`$; nonempty finite sets have an extreme
  point. OK (distinct points by the source's general-position convention).
- $`M=1`$ for binary weights: every exposed red has globally maximal weight. OK.

## 3. Edge cases and hypotheses

Positions with no red: statement vacuous. Positions where all reds are hidden:
the lemma says nothing (correctly flagged in the file). Coincident points would
break hypothesis (i), but the source assumes general position. Note the lemma
needs a *globally* maximal weight: the bundled control shows "heaviest exposed
point" is not optimal in general (490 of 2207 sampled cases with integer weights).

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| Dvořák–Nicholson, arXiv:2106.11247 v3, §§1, 5 | game definition, Conjectures 22–24, Prop. 25–26 | opened and read (PDF) |
| Matsumoto–Nakamigawa–Sakuma, Graphs Combin. 36 (2020) | origin of the game | via the source's introduction only |
| D. E. Brown–L. G. Brown, arXiv:1509.07533 | (added) greedy-on-legal-items not optimal in general | opened, introduction read |

## 5. Prior work

Queries: web search `"convex grabbing game" greedy move conjecture`; web search
on two-player antimatroid/persistent-availability games with greedy optimality;
grep of Cibulka et al. *Graph sharing games* (arXiv:1202.0847) and Brown–Brown
(arXiv:1509.07533) for greedy/maximum-weight statements. Only the source and its
mirrors discuss the conjectures, still listed as open. The exchange idea is in
the spirit of the source's Proposition 25, but the general inequality and the
proof of the conjectures were not found. Classification NO-EARLIER-MATCH
(negative search result; the lemma is simple enough that a folklore version may
exist).

## 6. Reproducibility

The proof needs no computation. Added `checks/sanity_exposed_max_optimal.py`
(SANITY-ONLY, standard library, exact integer orientation tests) and
`checks/REPLAY.md`. Command from the repository root:
`python3 results/graphs-and-algorithms/wave-54-6-convex-grabbing-greedy/checks/sanity_exposed_max_optimal.py`
— PASS in about 3 s; 45854 exposed-red moves and 30386 exposed-global-max moves
checked optimal over 150 random point sets of 3–9 points; control finds 490
non-optimal "heaviest exposed but not global max" moves.

## 7. Changes made

- `9d657a6` [Wave 54.6] Add SANITY-ONLY brute-force replay of the greedy-move theorem
- `33f9c9d` [Wave 54.6] Add precise statement, prior-work section and campaign header
- (this report) [Wave 54.6] Add first-read review report

## 8. Open gaps and coordinator requests

No gaps. Status changed ⬜→⚙️ (SANITY-ONLY check bundled). Requested shared-file
updates:
- `catalog.tsv` row Wave 54.6, `status` column: `⚙️`; `has_checks` column: `⚙️`.
- README / RANKING rows showing the status icon for Wave 54.6: ⬜ → ⚙️.
The scope/credit text in `catalog.tsv` is accurate (Prop. 25 equivalence and
Prop. 26 refutation are the source's) and needs no change.
