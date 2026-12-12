---
id: Wave 59.7
rank: 99
path: results/graphs-and-algorithms/wave-59-7-tree-diameter-distance-query-optimality-counterexample/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NO-EARLIER-MATCH — Gerbner–Imolay–Nagy–Patkós–Zólomy (DAM 393 (2026), arXiv:2509.23326) give only 2n−9 ≤ f_A(n) ≤ 2n−4
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: f_A(6)=7 and f_A(7)=9 (so the 2n−4 two-sweep bound is not optimal) are established by exhaustive minimax replays that run and check the stated claim, with Lean proving the game/strategy equivalence and the sweep-first bound; no earlier computation found.
---

## 1. Statement reviewed

f_A(n) = least k such that some deterministic adaptive strategy of at most k pair-distance
queries returns, for every labelled tree on n vertices, a pair at maximum distance (the pair need
not have been queried). Claims: f_A(6) = 7 and f_A(7) = 9 (both 2n−5); for every n ≥ 4 and every
root u, strategies that first query all n−1 distances from u need exactly 2n−4 in the worst case;
on the depth-two family the numeric diameter needs exactly r−1 post-sweep queries. Source MO
479713 (Coxteau, Sept 2024, "Is BFS optimal?"): the asker gives the two-sweep 2n−4, f(3)=2,
f(4)=4, and writes "I have the heavy suspicion that 2n−4 is the best possible". The entry answers
this suspicion negatively (n = 6, 7) and states it does not determine f_A(n) in general; scope
line accurate. I additionally ran the bundled script for n = 4, 5: f_A(4)=4, f_A(5)=6, so n = 6 is
the smallest counterexample (added to the proof).

Lean (`Wave59_7.lean`, `six_and_seven`): `Evaluations 6 7 → Evaluations 7 9 → ExactCost 6 7 ∧
ExactCost 7 9`, where `ExactCost n b` is "∀k, TreeSolvable n k ↔ b ≤ k" and `TreeSolvable` is
exactly the definition above (strategies may stop early, repeat queries; output pair must be
diametral in every tree). `Evaluations` are the two Boolean minimax results `wins` on the full
set of tree distance profiles, taken as premises. `Wave59_7Exact.lean` `complete_initial_sweep` /
`total_budget_exact` (all n ≥ 4, every root) and `numeric_family_exact` match the restricted
claims. Badge 🟢 and the SCOPES text are accurate. Small note: the n = 7 C++ replays fix the first
query to {0,1}, whereas the Lean premise `Evaluations 7 9` quantifies over all first queries; the
gap is the relabelling-symmetry argument (elementary, stated in the proof, not in Lean). For n = 6
the Python run decides the full game with no symmetry reduction, so `Evaluations 6 7` is
discharged directly.

## 2. Correctness

Lean covers the game/strategy equivalence (`wins_iff`), the derivation of exact cost from the
two evaluations, and the sweep-first and numeric results. Not covered by Lean: the finite
evaluations. I read both Python scripts and the no-symmetry C++ program in full. Prüfer decoding
and BFS distances are standard and correct; `decide`/`winning`/`play` implement exactly `wins`
(stop when some pair is diametral in all consistent trees; otherwise branch on splitting queries
over all nonempty answer classes). The C++ cache key is the transcript, which determines the
consistent set and the remaining budget within one budget loop (cache cleared per budget); 3-bit
answers fit (max distance 6), 21 pairs × 3 = 63 bits. The edge replay checks the JSON strategy on
all 1296 trees (worst depth 7, every output diametral) from an independent 5-edge-subset
generator. Sweep-first F₂ argument read for coherence (Lean-proved).

## 3. Edge cases and hypotheses

Trees counted as labelled (1296 = 6⁴, 16807 = 7⁵). Non-splitting queries are correctly skipped
(Lean proves this is harmless). Sweep result needs n ≥ 4 (stated). n ≤ 5: 2n−4 is exact.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 479713 (Coxteau 2024) | source question | opened via API: question, 1 answer (link to 2509.23326, Sept 2025), 8 comments |
| Gerbner–Imolay–Nagy–Patkós–Zólomy, arXiv:2509.23326 = Discrete Appl. Math. 393 (2026) 162–173, doi 10.1016/j.dam.2026.06.018 | bounds 2n−9 ≤ f_A ≤ 2n−4 | arXiv PDF opened, §1 and proof of Thm 1.1 read; journal data via Crossref (journal text not accessible; same reference count) |

The source line said the paper "gives 2n−9 ≤ f_A(n) ≤ 2n−4"; made precise (lower bound Thm 1.1;
upper bound from the question, reproved there).

## 5. Prior work

Queries: arXiv API `all:"distance queries" AND all:diameter AND all:tree`, `abs:"distance
queries" AND abs:tree`, `all:diameter AND all:"distance query"` (by date, newest first, to 10 Dec
2026); web searches for the exact problem and for citing/follow-up work of Gerbner et al.;
Zenodo `"distance queries" diameter`, `"distance queries" tree`, `"479713"`; zbMATH API
"distance queries diameter tree" (only the DAM paper); OEIS 2,4,6,7,9 and keyword searches (no
relevant entry); MO answers/comments. Gerbner et al. determine no small value and do not
conjecture sharpness of 2n−4 for small n. An MO comment (P. Alexandersson, 30 Sept 2024) suggested
an exhaustive min–max search; no values were posted. The sweep-first argument uses the same
"same side / opposite side" reduction as Gerbner et al.'s proof of Thm 1.1 (now credited).
Classification NO-EARLIER-MATCH (a negative search result).

## 6. Reproducibility

Theorem-critical: both bounds of f_A(6), f_A(7). Runs (clean worktree, 1 core):
`python3 checks/tree-diameter-prufer.py 6` 1.6 s, `6 5 False / 6 6 False / 6 7 True`, JSON
rewritten byte-identically; `python3 checks/tree-diameter-edge-replay.py` 0.4 s, worst case 7;
`g++ -std=c++17 -O3 checks/tree-diameter-n7-without-symmetry.cpp` then run: 61 s, budget 8 classes
1,2 fail and 3–6 pass, budget 9 all pass (as stated). Baseline `IndexError` for the Prüfer
script is the missing required argument (`6`), already documented in REPLAY.md; I added expected
outputs, runtimes and the computation role to REPLAY.md and the proof. The symmetric `n7.cpp`
was compiled but not run.

## 7. Changes made

- 40d4c6a [Wave 59.7] Add prior-work section, computation role and replay outputs
- (this commit) [Wave 59.7] Add review report

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `review/ARCHIVE-REQUESTS.md` §C, Wave 59.7 row: resolved — invocation is
  `python3 checks/tree-diameter-prufer.py 6` (documented in `checks/REPLAY.md`).
- `review/computation-roles.tsv`: Wave 59.7 🖥️ confirmed by review (theorem-critical).
- `formalization/SCOPES.md` (optional precision): "the seven-vertex replay fixes the first query
  by label symmetry; the Lean premise is the unreduced evaluation".
- Rank 99 looks appropriate: a clean, computer-assisted negative answer to the MO suspicion.
