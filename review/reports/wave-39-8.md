---
id: Wave 39.8
rank: 1737
path: results/graphs-and-algorithms/wave-39-8-c4-free-extremal-70-vertices/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NO-EARLIER-MATCH — known tables stop at n=40 (McKay/OEIS A006855); ER_8 deletion construction classical
replay: formalization/replays/check-wave39-8.sh — strict nine-module cold replay, 28 allowed-axiom reports
computation_role: SANITY-ONLY for the current closure — the historical external enumeration is superseded by the local degree-eight-cut proof
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: ex(70,C4)=301 — every necessary condition in the degree-profile certificate is valid, the enumeration is exhaustive, an independent re-implementation reproduces all stage counts (0 survivors, also with every threshold), the method never excludes known ex(n,C4) for n≤40, and the 301-edge ER_8-minus-3 witness checks out.
---

## 1. Statement reviewed

ex(70, C₄) = 301, where ex(n,C₄) is the maximum number of edges of a simple n-vertex graph with no
4-cycle (equivalently: no pair of distinct vertices has two common neighbours). TheoremDB P4426
(read 2026-12-10) asks exactly "Determine ex(70,C₄)"; it is listed as open with no references.

## 2. Proof read

Lower bound. ER_8 (points of PG(2,8), x ~ y iff x·y = 0, loops removed): 73 vertices, 9 absolute
points (the line x+y+z = 0 in characteristic 2) of degree 8, 64 of degree 9, 324 edges. Deleting
(1,1,1) (degree 9, non-absolute) and its two absolute neighbours (1,0,1), (1,1,0) (non-adjacent:
dot product 1) removes 9+8+8−2 = 23 edges → 301. OK; verified independently (§6), and 301 is the
best possible over all C(73,3) three-vertex deletions of ER_8.

Upper bound (theorem-critical computation). I re-derived every condition:
- Local capacity: the sets N(u)∖{v}, u ∈ N(v), are disjoint subsets of V∖{v}; if d(v) is odd, G[N(v)] has max degree ≤ 1 (a vertex with two neighbours in N(v) would share two neighbours with v), so some u₀ ∈ N(v) is isolated in G[N(v)] and u₀ lies in no N(u). Hence Σ_{u∈N(v)}(d(u)−1) ≤ 69 − [d(v) odd]. OK.
- Summing: Σd(d−1) + #odd ≤ 4830; with Σd = 604, Σ(d−8)(d−9) + #odd ≤ 206 (recomputed: 4830 − 9664 + 5040 = 206; code `defect` = 206). OK.
- Enumeration: degrees d ∉ {8,9} with (d−8)(d−9) ≤ 206 are exactly 0–7 and 10–22; multiplicities enumerated with remaining budget; counts of 8 and 9 forced by n = 70 and Σd = 604; leaf rejects negative counts and #odd > remaining budget. Every degree multiset of a 302-edge C₄-free graph on 70 vertices is enumerated exactly once. OK.
- Test 1 (S ≥ R): from Σ_{u∈N(v)} f(u) ≥ 8d(v) − 69 + [odd], f = 9 − d, summed over d(v) ≥ 9, dropping negative f and bounding each low vertex's contribution by d(u)·f(u). OK.
- Test 2 (U ≥ T): f(u) ≤ 1 + max(0, 8−d(u)); for d(v) ≥ 10 gives Σ_{u∈N(v),d(u)≤7}(8−d(u)) ≥ 7d(v) − 69 + [odd]; summing and bounding by Σ_{d(u)≤7} d(u)(8−d(u)). OK.
- Disjoint cuts L = {d ≤ a}, H = {d ≥ j}, j > a: e(H,L) ≥ a·D_H − 69|H| + #odd_H − Σ_{u∈L} d(u)(a−d(u)) (vertices outside L have degree ≥ a+1). Pair-count: Σ_{v∈H} C(|N(v)∩L|,2) ≤ C(|L|,2) and symmetric; convexity gives B(t,x) = t·C(q,2) + rq (x = tq + r), nondecreasing, so testing at the lower bound is valid. OK.
- Complementary cuts: e ≡ D_H (mod 2), D_L − e = 2e(L) ≤ 2C(|L|,2) (same for H), e ≤ |H||L|, and the "global" pair counts B(|H|, D_H−e) + B(|L|, e) ≤ C(|H|,2) (pairs in H with common neighbour in H, resp. in L, all distinct) and symmetric. The code loops over all admissible integers e. OK.
- Code details checked: 64-bit integers throughout (values small), `balanced` only called with t > 0 (guarded), no floating point, no hard-coded expected counts other than the diff against the bundled log. The tested thresholds are a subset (a ≤ 14, max(a+1, ⌊69/a⌋+1) ≤ j ≤ 16; complementary a ≤ 15) — legitimate since each test is necessary; now documented in the file.

## 3. Edge cases and hypotheses

Exactly-302 suffices (edge deletion preserves C₄-freeness). Isolated vertices / degree 0 are included in the enumeration. Triangles are allowed (C₄-free, not girth 5) and handled: the union bound is inside V∖{v}, and the odd-neighbourhood isolate argument uses only C₄-freeness.

## 4. Cited results

| citation | used for | how verified |
|---|---|---|
| ER/Brown polarity graph | lower-bound construction | rebuilt and checked by computer |
| Füredi 1983 (JCTB 34) / 1996 (JCTB 68) | context only (ex(73,C₄)=324) | FKNW intro and He–Ma–Yang abstract read; Füredi papers not opened |
| Firke–Kosek–Nash–Williford, arXiv:1201.4912 Thm 1 | context (ex(72,C₄)=316) | opened, Thm 1 and intro read |
| OEIS A006855; McKay extremal tables | known values n ≤ 40, none for 70 | opened |
| TheoremDB P4426 | problem statement | opened (statement, status open, 0 references) |

## 5. Prior work

Queries: TheoremDB page; OEIS A006855 (values to n = 40, Alekseyev upper bounds for 41–49); McKay's tables (exact to 40, lower bounds only to 49); web searches "ex(70, C4) 70 vertices 301 edges", "extremal C4-free graphs q²+q+1−k exact", "exact values ex(n,C4) new upper bounds … 2025 arXiv"; arXiv API for 1201.4912, 1309.6350, 1502.02722. Nothing gives ex(70,C₄) or a 302-edge exclusion. The method (degree/codegree counting with cuts) is in the classical Füredi/FKNW style; the finite certificate is new. NO-EARLIER-MATCH; the file's prior-work section now cites the construction and neighbouring exact values precisely (it previously cited none).

## 6. Reproducibility

- Bundled `bash checks/replay_c4free70.sh`: PASS, 13.0 s wall (8.2 s CPU), output and log diff identical; SHA-256 of the four bundled files match those recorded in PROOF.md.
- Independent re-implementation (written from the mathematics, different enumeration order, separate tests): `302` → `19515506 12660670 3426307 8151 0` (identical to bundled); with **all** thresholds (0 ≤ a < j ≤ 69, all complementary a) → also 0 survivors; `301` → `80177697 51874611 15655486 80853 33`, and the witness profile 7^7 8^14 9^49 is among the 33 survivors.
- Soundness test: the same conditions for general n (all thresholds) never exclude the known ex(n,C₄) for 10 ≤ n ≤ 40 (OEIS); they prove the known values for 15 ≤ n ≤ 21 and n = 34; for (n,m) = (72,316), (73,324) (attainable) they leave 58 and 29 profiles. A run at (70,301) with all thresholds was stopped at the 30-minute background limit (the bundled-threshold run at 301 completed, above).
- Witness rebuilt over GF(8) = F₂[t]/(t³+t²+1): 301 edges, no pair with two common neighbours, degree profile 7^7 8^14 9^49.
- Added to repo: `checks/independent_degree_certificate.cpp`, `checks/sanity_known_small_n.cpp`, `checks/independent_polarity_witness.py`, `checks/replay_independent.sh` (PASS, 3 min 11 s), `checks/REPLAY.md`.

## 7. Changes made

- 77d8863 [Wave 39.8] Add precise statement and make tested thresholds explicit
- 73d9486 [Wave 39.8] Credit the polarity construction and known exact values
- aae75e1 [Wave 39.8] Add independent certificate replay and small-n soundness test

## 8. Open gaps and coordinator requests

None. Optional catalog precision for credit_and_scope_notes: "Credits the classical ER_8 polarity-deletion construction and Füredi/FKNW-style counting; retained contribution is the exact n=70 upper certificate (no earlier value: tables stop at n=40)." The current `integration/ranking.tsv` assigns rank 1737.

## Ranked-closure campaign audit (2026-12-25)

The older report treated the external degree-profile enumeration as theorem-critical. The current Lean
development has since proved `no_surviving_profile` locally: `graph_survives` derives every `Survives`
field from an actual graph, and the degree-eight complementary cut contradicts the aggregate estimates.
Thus `ex_70_C4`, and the new alias `wave39_8_ranked_closure`, need no external enumeration premise.
The literal 301-edge witness is also kernel-checked.

Added `WAVE39-8-SCOPE.md` and replaced the warm replay with a strict nine-module cold replay. All 28
reports contain only `propext`, `Classical.choice`, and `Quot.sound`; the manuscript and README now
identify the older external computation as historical sanity rather than a current premise.
