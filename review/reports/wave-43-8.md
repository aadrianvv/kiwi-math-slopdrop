---
id: Wave 43.8
rank: 93
path: self-posed/wave-43-8-weighted-graphical-degree-count/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — weighted/ordered extension of the Barnes–Savage (EJC 1995) Durfee-square recurrence (Nash-Williams criterion) and Wang's degree-sequence DP (Discrete Math. 2019)
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The weighted Durfee-index dynamic program is correct and polynomial; its graphicality test and recursion structure are the Nash-Williams criterion and Barnes–Savage recurrence (now credited, dead link fixed), the new part being the exact weighted bookkeeping for ordered draws, typed vertices and the bipartite case.
---

## 1. Statement reviewed

For n and rational weights w_0..w_{n−1} ≥ 0, the sum over tuples (d_1..d_n) ∈ {0..n−1}^n that are
degree sequences of labelled simple graphs on [n] of Π w_{d_i} is computable with O(n^9)
arithmetic operations (O(n^5) stored entries) and polynomial bit complexity; for any fixed number
s of laws with prescribed vertex types in O(n^{9+3s}); and the analogous bipartite sum (pairs of
labelled degree vectors realizable by a p×q 0/1 matrix) in polynomial time. Self-posed follow-up to
MO 518376 (2026-12-02, "probability that n ordinary dice form a degree sequence"; opened via SE
API, three answers). The entry is explicit that the D6 question is already answered and that it
poses a generalization. Added a precise statement and a scope/credit header line (the header had
none).

## 2. Correctness

No Lean. Read in full:
- Reduction: with h the Durfee index, a_i = d_i − h + 1, b_i = #{j > h : d_j ≥ i}, checked that
  b_j − a_j + 1 = π'_j − π_j (antirank), so "s_i ≥ 0 for i ≤ h, s_h even" is exactly the
  Nash-Williams/Hässelbarth criterion plus parity (degree sum = h(h−1) + Σa + Σb). Uniqueness of
  h and of (a, b) per histogram; the constructed tuple has Durfee index exactly h (d_{h+1} ≤ h).
- Label bookkeeping: verified U = h + b − i + 1 + r against the code's update in both the
  run-closing and run-continuing cases; closed runs have degree ≥ h + 1; the degree-h vertices
  (top run with a = 1 and bottom survivors) are allocated as one undivided group, avoiding the
  top/bottom double count; the final a > 1 run uses binom(b + nr, nr). Each labelled tuple is
  counted once with its weight.
- Complexity: states (v, r, b, s) = O(n^3)·O(n^2), O(n^2) transitions, O(n^2) (h, i) pairs; type
  version multiplies by (n+1)^s states and (n+1)^{2s} transitions. Correct.
- Bipartite: b_i is the conjugate of the right vector; Gale–Ryser in prefix form with s_p = 0
  (total equality since right degrees ≤ p). Read for coherence; the replay checks it against
  matrices.
No issue found.

## 3. Edge cases and hypotheses

All-zero tuple (h = 0) handled separately; zero weights (gaps) handled by skipping; degrees ≥ n
excluded. Recomputed independently: the D6 count for n = 15 by brute force over histograms is
235092492288 = 6^15/2 (so the probability is already 1/2 at n = 15, as the gist says; the MO answer
claiming "p_n = 1/2 ⇔ n ≥ 16" is wrong in the "only if" direction — not this entry's claim).

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 518376 | source / D6 case | opened (SE API: question, 3 answers) |
| gist siddsg7/54df547… | D6 values n ≤ 14, n ≥ 15 is 1/2, asymptotics | opened (raw); values match the replay |
| Barnes–Savage, EJC 2 (1995) #R11, doi:10.37236/1205 | polynomial recurrence for graphical partitions; (added) Nash-Williams criterion and EG beyond the Durfee size | opened, §1–2 read; old link (eliza.csc.ncsu.edu PDF) now serves an unrelated site — replaced by DOI |
| OEIS A005155 | equal-weight values | opened (JSON); a(10), a(12), a(16) match |
| (added) Wang, Discrete Math. 342 (2019) 888–897, arXiv:1604.04148 | DP on Barnes–Savage for D(n); unordered only | arXiv v3 opened, intro read; journal data via Crossref |
| (added) Arratia–Liggett, Ann. Appl. Probab. 15 (2005) | asymptotic probability of i.i.d. graphical sequences | cited in an MO answer; not opened |
| (added) Sierksma–Hoogeveen, JGT 15 (1991) 223–231 | name of criterion | bibliographic data from Barnes–Savage's reference list; not opened |

## 5. Prior work

Queries: arXiv API `abs:"degree sequences" AND abs:counting AND abs:polynomial`, `abs:"graphical
partitions"`, `abs:"graphical sequences" AND abs:"number of"`, `abs:"degree sequence" AND
abs:"i.i.d." AND abs:graphical`, `abs:"labeled/labelled degree sequences"`, `abs:"degree
sequences" AND abs:zonotope`, `abs:"bipartite degree sequences" AND abs:count*`; Crossref for
Barnes–Savage and Wang; OEIS A005155. Closest: Barnes–Savage (same criterion, same Durfee-square
recursion, counts partitions), Wang (DP for unordered sequences of length n; explicitly sets
ordered sequences aside, pointing to Stanley), arXiv:2510.00007 (graphical partitions with
restricted parts; probabilistic bounds only), Arratia–Liggett (asymptotics). No exact weighted
ordered algorithm found. NEW-EXTENSION: what is added is the exact weighted, ordered, typed and
bipartite evaluation.

## 6. Reproducibility

From the entry directory: `python3 checks/replay-weighted-graphical-degrees.py` exit 0, 1.3 s,
"180 exact histogram-law comparisons; all known D6 counts matched" + A005155 values for n = 10, 12,
16 (baseline last line "16 1902469319507438352" matches); `…-degree-types.py` exit 0, 0.2 s, "108
exact comparisons…"; `…-bipartite-degrees.py` exit 0, 0.6 s, "48 independent weighted checks…".
Code read: the first is a direct implementation of the DP vs Erdős–Gallai brute force; the other
two compare with degree vectors of all labelled graphs (n ≤ 6) / all binary matrices (p, q ≤ 4).
SANITY-ONLY. Added a Reproducibility section with commands and expected output.

## 7. Changes made

- 187d6ac [Wave 43.8] Credit Nash-Williams/Barnes-Savage/Wang, fix link, add statement and replay
- (this commit) [Wave 43.8] Add review report

## 8. Open gaps and coordinator requests

No gaps. Shared-file requests:
- `catalog.tsv` credit column (currently empty): "Graphicality test is the Nash-Williams
  (Hässelbarth) Durfee-square criterion; the dynamic program extends Barnes–Savage (EJC 1995) and
  Wang (Discrete Math. 2019); equal weights = OEIS A005155 (Stanley); D6 case answered on MO 518376;
  asymptotics Arratia–Liggett 2005. New: exact weighted evaluation for ordered draws, fixed number
  of laws, bipartite analogue."
- Rank 93: this is a modest algorithmic extension of a 1995 recurrence; a lower rank would be
  defensible (coordinator's call).
- `ARCHIVE-REQUESTS.md` (if tracked): the Barnes–Savage URL in this entry was dead and is replaced
  by the DOI; original wording: `[Barnes–Savage](https://eliza.csc.ncsu.edu/papers/Barnes-Savage-Count-EJC-1995.pdf)`.

## Addendum (11 December 2026): Zenodo comparison

Z. He, Zenodo 10.5281/zenodo.24767679 (record created 3 December 2026, 02:47 UTC, before this
repository's first commit) answers the D6 question that the entry already treats as known, and gives
closed-form graphicality probabilities for biased $b$-faced dice at lengths $n\ge\lfloor(b+2)^2/4\rfloor-2$,
a special regime of the entry's weighted evaluation. The polynomial-time algorithm for all $n$, the
several-law and the bipartite versions are not in the record. The verdict and the prior-work class
are unchanged; a credit sentence was added to the proof file. The comparison is recorded in `review/notes/zenodo-compare-reviewed.md`.
