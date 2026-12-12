---
id: Wave 49.8
rank: 239
path: results/graphs-and-algorithms/wave-49-8-circulant-jump12-exact-on-4-mod-5/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — TheoremDB P3844 open; method is the Fisher–Spalding (1997) min-plus transfer approach; jump-10 analogue on ProofXiv (Dec 2026) is a different graph
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: γ(C(n;1,12)) = (n+11)/5 for all n ≥ 164, n ≡ 4 mod 5 (so γ(C(269;1,12)) = 56); the C++ lower-bound certificate (0.6 s) and the Python upper-bound check replay, and an independent re-implementation reproduces 583 starts, 1,627,714 states and no closing walk.
---

## 1. Statement reviewed

G_n = C(n; 1, 12) (x ~ x±1, x±12 mod n). Claim: γ(G_n) = (n+11)/5 for n ≥ 164, n ≡ 4 (mod 5); the
upper bound holds for n ≥ 39 in that class; in particular γ(C(269;1,12)) = 56. Source: TheoremDB
P3844 (page fetched: "Let G have vertex set Z/269Z, with x adjacent to x±1 and x±12. Determine
the domination number γ(G)"; status open, no records). The entry answers it and proves a
residue-class formula. Scope line and title accurate. No Lean badge.

## 2. Correctness

The computation is the proof; I read the argument and the code.
- Automaton: state before transition i = (x_{i−12}, …, x_{i+11}); appending b = x_{i+12} has cost
  e_i = x_{i−12} + x_{i−1} + x_i + x_{i+1} + b − 1 (bits 0, 11, 12, 13 in the code) ✓. For n ≥ 25
  the five neighbourhood points are distinct, dominating sets ↔ closed walks of length n with all
  costs ≥ 0, total cost 5|S| − n ✓.
- Zero-cost graph: out-degree ≤ 1 (b = 1 − t) and in-degree ≤ 1 (dropped bit = 1 − (s10 + s11 +
  s12 + s23)) ✓, so paths and cycles; the code walks every path from each in-degree-0 state,
  asserts no state is visited twice, adds the 5-cycle at 541200 and asserts every one of the
  2^24 states was visited, so there is no other zero-cost cycle ✓.
- Run argument: |S| < (n+11)/5 and n ≡ 4 ⇒ cost ≤ 6 (≡ 1 mod 5, ≥ 1); ≤ 6 positive steps on a
  cycle of length n leave a zero run ≥ ⌈(n − 6)/6⌉ ≥ 27 for n ≥ 164 ✓ (159 gives only 26).
- Search: for each of the 583 states with a 27-step zero run (pairs (chain[j], chain[j+27]) on
  paths and the 5 cycle states), Dijkstra over (state, length mod 5) from (head, 2) to (start, 4)
  with costs capped at 6 and invalid (negative) transitions excluded; no target reached ✓. This
  covers all lengths at once, hence all n ≥ 164 in the class ✓.
- Upper bound: w (39 bits, cost 11) and z = 10000 (cost 0) are closed walks at 541200, so
  w z^k gives a dominating set of size (n+11)/5 at n = 39 + 5k ✓; I checked the explicit 56-set for
  n = 269 directly ({0,4,5,9,10,14} ∪ {19,24,…,264}).
Independent re-implementation (scratch, Python/numpy, state bits in reversed order, own
transition and own Dijkstra): max zero-cost in-degree 1; states with ≥ 26/27/28/50/100 zero
steps: 704/583/462/16/5; the 5 survivors form the single cycle of length 5; searches from the 583
heads: 0 closing walks, 1,627,714 reachable product states in total — identical to the bundled
figures (3.5 s).
What the computation establishes: lower bound γ ≥ (n+11)/5 for every n ≥ 164, n ≡ 4 mod 5 (C++
certificate plus the run argument); upper bound γ ≤ (n+11)/5 for every n ≥ 39, n ≡ 4 mod 5
(concatenation, with 113 direct checks n ≤ 599 in Python). Nothing is claimed for 39 ≤ n < 164.
The "Independent check at n=269" section's enumeration (36,315 × 3,280,455 triples) is not
bundled; its arithmetic inputs check out (3229, 21521 prime; 776, 2609 and 529, 6021 have order 269
and are roots of F) but I did not rerun the enumeration. It is not needed.

## 3. Edge cases and hypotheses

n ≥ 25 needed for the walk ↔ cyclic word correspondence and five distinct neighbours; the
theorem's n ≥ 164 and the construction's n ≥ 39 are both above it. Residue bookkeeping: head at
27 mod 5 = 2, target 4 ✓. Assertions are live only without NDEBUG; the documented command keeps
them.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| TheoremDB P3844 | the question | page fetched and read |
| Fisher–Spalding (1997), "Domination of circulant graphs: an example of min-plus algebra" | context (method); name corrected from "Spaulding" | zbMATH record and review read |
| ProofXiv f25c9712 (jumps 1 and 10) | context | page resolves; title and dates read (submitted 1 Dec 2026) |

## 5. Prior work

arXiv: `abs:"domination number" AND abs:circulant` (9), `ti:domination AND ti:circulant` (11):
rainbow/integer/exponential domination, efficient domination (incl. 2610.37167), Shparlinski's
construction; none gives jump 12. zbMATH `ti:domination & ti:circulant` (22): exact values only
for small jumps (C(n;1,2), C(n;1,3), C(n;1,4), Rad 2009 for ⟨1,3⟩), bounds (Tamizh Chelvam–
Mutharasu 2012), efficient domination (two chord lengths: Obradović–Peters–Ružić 2007; 2013,
2014), Fisher–Spalding 1997; Alphonse–Shailaja–Sinha, ENDM 2016 "Domination on circulant graphs
with two chord length" — review not available and paper not accessed. OpenAlex "domination
number circulant graphs" (newest 30): nothing relevant. Zenodo: `"P3844"` (0),
`description:circulant AND description:domination` (3, unrelated), `title:circulant AND
title:domination` (2, unrelated), `description:"269" AND description:circulant` (1, Ramsey
certificates), `description:theoremdb AND description:circulant` (0). TheoremDB itself lists the
problem as open with no records. Classification NO-EARLIER-MATCH (I could not open the ENDM 2016
paper; it concerns two chord lengths and may contain general bounds, but a jump-12 exact formula
there is unlikely given TheoremDB's open status).

## 6. Reproducibility

Clean worktree, g++ 13.3, Python 3.13:
- `g++ -std=c++17 -O2 -o circ checks/check-circulant-269.cpp && ./circ` → `starts 583, reachable
  total 1627714, closed residue-4 0`, exit 0, 0.55 s, peak RSS 22 MB.
- `python3 checks/check-circulant-269-upper.py` → `113 explicit domination witnesses at orders
  39,44,...,599`, exit 0, < 0.1 s (matches `replay-baseline.tsv`; the C++ file is not in the
  baseline, which only runs Python).
Code read in full: no truncation (all 2^24 states asserted visited; exact integers; asserts on
583 and 1,627,714 are consistent with my independent counts, not just hard-coded). Added a
Reproducibility section with commands, expected output, runtime and what each part establishes.

## 7. Changes made

- 80a3441 [Wave 49.8] Document the replay and what it establishes; fix a citation name
- [Wave 49.8] Add review report (this file)

## 8. Open gaps and coordinator requests

No open gap. Requests:
- `review/replay-baseline.tsv` / `tools/replay_all.sh` cover only Python: the theorem-critical
  C++ check of Wave 49.8 is outside the baseline; consider adding it (command above).
- `review/ARCHIVE-REQUESTS.md`: the "secondary replay" for n = 269 (root-of-unity triple
  enumeration) is described but not bundled.
- `catalog.tsv` credit column: "Transfer-matrix (min-plus) method: Fisher–Spalding (1997).
  Question: TheoremDB P3844 (open)."
- Rank 239 fine.
