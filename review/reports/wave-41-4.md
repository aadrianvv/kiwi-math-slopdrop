---
id: Wave 41.4
rank: 1166
path: results/enumerative-combinatorics/wave-41-4-stankova-213-123-confluence/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — Stankova EJC 14 (2007) #R56 poses it; no later proof found (Vatter 2026 survey silent)
replay: formalization/replays/check-wave41-4-cold.sh — strict three-module cold replay, nine allowed-axiom reports
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Termination + Newman's lemma + an exact reduction of every fork to a proper Young diagram on 4–6 dots + an exhaustive n ≤ 6 check (re-implemented independently) prove Stankova's Conjecture 1; only citation and exposition fixes were needed.
---

## 1. Statement reviewed

Stankova's conventions (arXiv:math/0609644v1 Defs. 2, 5, §3.5; EJC 14 (2007) #R56): matrices
coordinatized from the bottom-left, Young diagram $Y$ top-left justified and proper (contains the
SW–NE diagonal); a dot set forms $\tau$ *in* $Y$ iff all row/column intersections lie in $Y$, i.e.
iff (column of rightmost dot, row of lowest dot) $\in Y$. A (213)→(123) move on a (213)-pattern
$(\alpha\beta\gamma)$ in $Y$ swaps the rows of $\alpha,\beta$.
**Theorem.** For every $n$, every proper $Y$ of size $n$ and every transversal $T\in S_Y$, every
maximal sequence of (213)→(123) moves from $T$ ends at the same $T'\in S_Y(213)$.
This is verbatim Conjecture 1 (§6.3; arXiv v1 p. 24, EJC p. 28). Companion (not credited): among
the 30 directed length-3 rules σ→τ exactly 132→123, 213→123, 231→321, 321→231, 321→312 have
unique terminal forms on all Young diagrams.

## 2. Proof read

- Coordinates: floors $f$ nondecreasing, proper iff $f_i\le i$; the move predicate
  $f_k\le p_j<p_i<p_k$ is exactly "213 lands in Y" (corner cell (k, p_j)). Matches Stankova's
  remark after Def. 5. **OK.**
- Termination: swapping an inverted pair at positions i<j lowers inv by 1 + 2·#{i<l<j :
  p_j<p_l<p_i}. **OK** (Stankova states the same).
- Six-dot reduction: restricting to the ≤6 witness columns and their rows gives a top-left
  justified diagram (deleting rows/cols preserves this), proper since it carries a transversal;
  both fork moves stay legal; every move of the restricted system lifts (legality depends only on
  the corner cell, present in the restriction iff present in Y; outside columns fixed; the row set
  of X is invariant). So a join downstairs is a join upstairs. |X|=3 gives identical moves, so
  |X|∈{4,5,6}. **OK** — I checked every overlap type is covered: X is just the union of the two
  witness triples, whatever their interleaving or shared columns, so no case is missed.
  Added in the file: the |X|≥4 remark, properness, and the explicit statement that unique
  terminal forms on all diagrams with ≤6 columns imply local confluence (children's terminal sets
  are subsets of the singleton terminal set of p).
- Uniqueness by strong induction on inversions (Newman's lemma). **OK.**
- Minimal-board paragraph: the pointwise-largest nondecreasing floor vector with f_i ≤ p_i and
  f_k ≤ p_j is obtained by suffix minima; joinability is monotone in the board. **OK** (only used
  by the SANITY-ONLY second check).
- Surjection ξ: reverse moves (123)→(213) use the same 3×3 box, so reversing gives legal forward
  moves. **OK**; this consequence is Stankova's, credited.
- Companion: σ→τ moves are strictly lex-monotone (first differing position is the first index
  where σ, τ differ), hence terminating; same reduction to ≤6 columns. **OK.**
Recomputed: all table entries (shapes 1,2,5,14,42,132; transversals 1,3,15,105,945,10395 =
(2n−1)!!; distinct-child forks 0,0,0,5,250,9107; join radius ≤ 2 on all shapes) with my own
implementation (§6), and the companion classification.

## 3. Edge cases and hypotheses

n ≤ 3: no forks. Forks whose two witnesses share the swapped pair but differ in k produce the same
child (no fork) — handled. Non-proper diagrams have no transversals, so excluded harmlessly. The
reduction has no size cutoff: it applies to every n. The theorem is about Stankova's orientation;
under Vatter's (2026) Ferrers-board orientation the pattern names differ (there {123,321,213} is a
shape-Wilf class), which is why Stankova has strict |S_Y(213)| < |S_Y(123)| for some Y — not a
conflict.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Stankova, arXiv:math/0609644v1 = EJC 14 (2007) #R56, Defs. 2,5, §3.5, §6.3 Conj. 1, §6.6, Fig. 13 | definitions, conjecture, ξ remark, 31524 example | opened and read both versions (Conj. 1 at arXiv p. 24, EJC p. 28) |
| Newman, Ann. Math. 43 (1942) | terminating + locally confluent ⇒ confluent | standard; the file also gives the direct induction |
| Claesson, arXiv:2012.15309 | contrast only (consecutive-factor rewriting) | abstract read |
| "MathDB 380054" (old credit line) | — | could not be identified; removed from the scope line |

## 5. Prior work

Queries: arXiv API `all:"shape-Wilf"` (sorted by date, through 2026-12), arXiv
`au:Claesson AND ti:rewriting`; web searches "Stankova Shape-Wilf-ordering conjecture (213) (123)
moves terminate same transversal", "213 123 moves Young diagram transversal confluence unique
terminal", "Stankova conjecture shape-Wilf (213)→(123) rewriting". Read Vatter, *An assortment of
problems in permutation patterns* (arXiv:2602.16355v4, DMTCS 2026) including its update section:
it discusses Stankova's ordering but not Conjecture 1. No proof or disproof found.
Classification NO-EARLIER-MATCH (negative search; ingredients Newman's lemma/critical pairs are
standard and credited). Public proof-agent repository comparison could not be repeated: GitHub
search was not available from this environment.

## 6. Reproducibility

Theorem-critical: block 1 of `stankova-confluence.py` (all floor vectors f_i ≤ i, n ≤ 6, all
permutations on the board, asserts a single terminal form). Code read: no truncation, exact, no
symmetry reduction, the move predicate is the stated one. Block 2 and the classifier are sanity.
Runs (clean worktree, Python 3.13): `stankova-confluence.py` 0.2 s PASS, output identical to the
table (sha256 854e120e…); `young-pattern-rewrite-classification.py` 2 s PASS (5 confluent, 25
counterexamples, 312→321 at (1,1,1,1,2) 31524). Added `checks/independent-grid-check.py`
(cell-set diagrams, full Definition 5 grid test): 14 s, same counts, all-shapes join radius 2,
same five confluent rules. Added `checks/REPLAY.md` with commands, runtimes, hashes.

## 7. Changes made

- 5bd1fcf [Wave 41.4] State Conjecture 1 in Stankova's conventions and spell out the six-dot reduction
- 9494b2c [Wave 41.4] Correct source citation and credit lines; add prior-work and reproducibility sections
- 29f6962 [Wave 41.4] Add independent grid-definition replay and REPLAY.md

## 8. Open gaps and coordinator requests

No open gaps. Shared-file requests:
- `catalog.tsv` row Wave 41.4: `source` → `Stankova, EJC 14 (2007) #R56 (arXiv:math/0609644), §6.3 Conjecture 1`;
  `credit_and_scope_notes` → `Proves Stankova's Conjecture 1 via termination, Newman's lemma and a theorem-critical exhaustive check on proper Young diagrams with ≤6 columns; the inequality |S_Y(213)| ≤ |S_Y(123)| and the injection ψ are Stankova's. Companion classification of the 30 length-3 rules is not separately credited.`
- `RANKING.md` row 3 (Wave 41.4): replace the link text `Stankova 2006 journal version, §6.3 Conjecture 1` by `Stankova, EJC 14 (2007) #R56, §6.3 Conjecture 1`.

## Ranked-closure campaign audit (2026-12-25)

Replaced the OOM-prone monolithic size-five reduction with 126 independent row certificates. Kernel-checked equalities identify the explicit 120-permutation and 126-monotone-floor lists with the actual filtered enumerations, and the final board proof reapplies every row theorem. Disjoint witness triples are handled by the existing algebraic commutation proof, so the non-disjoint size-five certificate covers the complete at-most-six-dots fork reduction.

Added `wave41_4_ranked_closure` for the arbitrary-order unique-terminal statement. The strict three-module cold replay exited zero with nine reports using only `propext`, `Classical.choice`, and `Quot.sound`. Every large row uses `decide +kernel`; external enumeration is not a premise. See `formalization/WAVE41-4-SCOPE.md`.
