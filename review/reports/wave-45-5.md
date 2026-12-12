---
id: Wave 45.5
rank: 68
path: results/graphs-and-algorithms/wave-45-5-planar-specialty-question-24/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NO-EARLIER-MATCH — Sah–Sawhney (arXiv:1801.02532) Thm 23 (N ≥ 33), N = 30 and witnesses I', I''; McKay MO 273694 fixed-order maxima
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The Lean theorem is exactly the 22-value answer to Sah–Sawhney Question 24 under explicit planar-fact and replay premises; the full replay reproduces the record in 12 s, the C++ scan covers every required case, and an independent 13-vertex enumeration confirms the Schmeichel–Hakimi premise; edits add credit and replay roles.
---

## 1. Statement reviewed

For each N ∈ {10,…,32}∖{30}, the maximum of S(G) = Σ_{uv∈E} min(deg u, deg v) over all finite
simple planar graphs with exactly N edges (any order) is the tabulated value (34, 38, 48, …, 137,
151, 155). Source arXiv:1801.02532, §5, Question 24 (PDF read): "What is the maximum specialty of
a planar graph when restricted to N edges with N between 10 and 32 but not equal to 30 edges?" —
exactly the entry's question. Lean: `KiwiLean.Wave45_5.exact_planar_specialty (geometry :
PlanarInputs) (scan : CatalogueReplay) (profiles : FiniteProfileCheck) (hm : InRange m) :
IsGreatest (planarScores m) (answer m)`, with `planarScores m` = specialties of finite simple
graphs with a plane drawing by simple continuous arcs and exactly m edges, `InRange m` = 10 ≤ m ≤
32 ∧ m ≠ 30, `answer` the same 22-entry table (checked against PROOF.md). Separate endpoint
theorems `exact_planar_specialty31/32` assume only Fáry, one-point union, Euler (and the
Schmeichel–Hakimi obstruction for 32). So the Lean statement is the entry's theorem conditional
on explicit premises; the 🟢 badge and the SCOPES text describe this accurately (the catalogue-
completeness premise is a computational fact, which "stated published planar facts" slightly
understates, but LEAN-REPLAY.md is explicit).

## 2. Correctness

Lean covers the reductions and the 31/32 endpoints (supporting file read for coherence only).
Read in full the part outside Lean — the premises' computational content:
- `check-planar-specialty-10-29.cpp` read: n_0 = ⌊(m+8)/3⌋ = ⌈(m+6)/3⌉; minimal-order graphs
  are triangulations on n_0 vertices minus ≤ 2 edges (3n_0−6−m ∈ {0,1,2}), all such deletions
  enumerated with degrees recomputed; layer bound B(H) as in the text (min of P(h), ⌊(D_H−1)/2⌋,
  m−l, m−D_L+min(P(l),⌊(D_L−1)/2⌋); e(H) = m − D_L + e(L) re-derived); all partitions of 2m with
  n_0 ≤ n ≤ m+1 parts and d_1 < n enumerated; exceptions asserted equal to the three residual
  profiles; residual families enumerated correctly (two leaves at a ≤ b on 9/10-vertex
  triangulations; for 29 the pendant path a–x–y is encoded via b = n, giving weights
  min(d_a+1,2) and 1); non-adjacent 29 case 145 − 10 = 135 checked by hand. Values asserted, not
  merely printed. Exact integer arithmetic throughout.
- Catalogue completeness: counts 1, 2, 5, 14, 50, 233, 1249, 7595 equal OEIS A000109 (known
  triangulation counts); the independent generator reproduces them and the Python bijection
  check passes.
- Schmeichel–Hakimi premise (no planar graph with degrees 5^12,4): paper not accessible (SIAM
  403). Independent check: such a graph is a 13-vertex triangulation minus one edge, so the
  triangulation would have degrees (6,5^12) or (6,6,5^10,4) with the 6s adjacent. I ran the
  bundled generator extended to n = 13 (scratch copy, 54 s): 49566 triangulations (= A000109),
  none with (6,5^12), exactly one with (6,6,5^10,4), whose 6-vertices are non-adjacent. Premise
  confirmed.

## 3. Edge cases and hypotheses

N = 30 excluded as in the source (icosahedron optimal, proved by Sah–Sawhney). Disconnected
graphs reduced by one-point union (premise, standard). Larger-order optimum at 26 edges (122 vs
120 at minimal order) is real and has an explicit witness (Lean-checked drawing).

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Sah–Sawhney, arXiv:1801.02532 | Question 24, Thm 23, layer identity, N = 30, I', I'' | opened, §§1, 4, 5 read |
| McKay, MO answer 273694 (question 273670) | fixed-order maxima n = 3..18 | opened via API; values 48, 60, 78, 93, 112, 127 match the table at 12..27 edges |
| Schmeichel–Hakimi, SIAM J. Appl. Math. 32 (1977) 598–609, Thm 2 | (5^12,4) obstruction | metadata via Crossref; paper not accessible; statement independently confirmed by 13-vertex enumeration |
| Brinkmann–McKay plantri; OEIS A000109 | catalogue | counts compared |

## 5. Prior work

Queries: arXiv `abs:specialty AND abs:planar` (0), `abs:"sum" AND abs:"min" AND abs:degree AND
abs:planar AND abs:edges AND abs:maximum` (only the source), `all:Sah AND all:Sawhney AND
all:Zagreb`; Semantic Scholar citations of 1801.02532 (6 chemical-index papers, none on Question
24); OpenAlex search; web search "maximum sum of min degrees over edges planar graph given number
of edges Sah Sawhney question 24 specialty". No answer found. `NO-EARLIER-MATCH`; the method
(layer bound) is the source's, the new content is the finite exclusion and the endpoint proofs.
The file's prior-art paragraph was accurate; I added the source quotation and the credit for the
layer identity, the N = 30 proof and the I'' witness.

## 6. Reproducibility

`bash results/graphs-and-algorithms/wave-45-5-planar-specialty-question-24/checks/replay-planar-specialty.sh`
from the repository root: exit 0, 12 s, stdout identical to `checks/REPLAY.txt` (the per-order
counts go to stderr). The Python sub-check alone matches the baseline row. THEOREM-CRITICAL for
10–29 (Lean premises); the 31/32 Python scan is SANITY-ONLY. Added a campaign reproducibility
note.

## 7. Changes made

- a718321 [Wave 45.5] Credit Sah–Sawhney ingredients and document replay roles
- (this commit) [Wave 45.5] Add review report — campaign header line

## 8. Open gaps and coordinator requests

None. Optional SCOPES wording (shared file): "… the bundled exact catalogue replays (catalogue
completeness is a computational premise) and stated published planar facts." Rank 68 reasonable.
