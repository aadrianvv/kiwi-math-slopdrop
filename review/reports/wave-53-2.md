---
id: Wave 53.2
rank: 243
path: results/enumerative-combinatorics/wave-53-2-williams-cyclic-labelings/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: PARALLEL-WORK — Z. He, Zenodo 10.5281/zenodo.24807904 (created 2026-12-04 01:53 UTC): same recurrence, counts to n=7, same lower bound, equivalent completion test, and more
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The subset recurrence for Williams's cyclic edge labelings of K_n, the counts 3, 48, 5150, 4218480, 29491019922, 1989939413819392 (n = 3..8; Williams's tentative n = 6 value 4218360 is off by 120), the subset-DP completion test and the product lower bound are correct; a Zenodo note of 4 Dec 2026 contains all of it except the n = 8 count.
---

## 1. Statement reviewed

X_n = total orders of the edges of K_n (vertices 1..n on a circle) such that for every i < j < k the
restriction is a cyclic rotation of (ij, jk, ik). Claims: (a) the subset recurrence D(S) computes
|X_n| = D(E) (with the rotation normalisation |X_n| = N·D-from-{e₀}); (b) the table n = 3..8;
(c) a partial injective numerical labelling is completable iff the pinned-label-restricted D(E) > 0;
(d) log|X_n| ≥ N log n − O(N).

Source: N. Williams, "The Full Twist", Oberwolfach Report 2/2026 (Enumerative Combinatorics, January
2026), open problem session, §3, pp. 144–145 (opened). Problem (1): "Tell me about cyclic labelings — for
example, enumeration or asymptotics for |X_n|." Problem (2): characterize completable partial cyclic
labelings; connectivity under local moves (a)–(c) is expected. The entry's convention agrees with the
source: I checked that Williams's K₅ example word (15)(13)(12)(24)(23)(35)(34)(14)(45)(25) satisfies it.
The entry answers (1) by an exponential exact algorithm plus counts and a crude lower bound, and the
first sentence of (2) by an algorithm (no structural criterion, no polynomial bound — said explicitly);
connectivity and the braid conjecture are explicitly excluded. Scope line and catalog/ranking blurb
are accurate. No Lean badge.

## 2. Correctness

Read in full. The triangle test (when the second edge of a triangle enters, the edge already present
must be its cyclic predecessor; the first and third insertions are automatic) is right, and it depends
only on the used set, so the recurrence holds ✓. Cyclic shifts of the whole word preserve every
triangle's cyclic order, so orbits have exactly N words, one starting with any fixed edge ✓ (and the
entry correctly warns that this normalisation is not valid with pinned labels). Completion criterion:
with full-subset states, |S| fixes the next label, so forcing the pinned edge or excluding pinned edges
is exact ✓. Lower bound: no triangle has two edges with the same endpoint sum, and decreasing-sum order
induces (jk, ik, ij) ✓; 2n−3 layers and convexity give Σ log b_s! ≥ N log n − O(N) ✓. 28! < 2¹²⁸ ✓.

Recomputation: my own Python DP (forward over used sets, no rotation normalisation, written without
looking at the C++) gives 3, 48, 5150, 4218480, 29491019922 for n = 3..7 (5 s). For n = 8 my Python run
was stopped after about 20 minutes wall time (6 CPU-minutes, 2 GB) without finishing; the n = 8 value
rests on the bundled C++ only. The n = 6 discrepancy with Williams's tentative 4,218,360 is confirmed
by three implementations (bundled DP, bundled literal triangle test, mine) and agrees with the Zenodo
note below.

## 3. Edge cases and hypotheses

n = 3: 3 ✓. The literal checker also uses the rotation normalisation (labels edge 0 first), but tests
every triangle directly; my DP does not normalise. Orientation does not affect counts (reversal).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Williams, OWR 2/2026 §3 pp. 144–145 | problem, definition, n ≤ 5 counts, tentative n = 6 | opened (EMS Press PDF), read in full |
| Defant–Williams, arXiv:2608.06225 §5.3 (added) | context; same counts incl. 4,218,360 | opened, §5.3 read |
| Z. He, Zenodo 24807904 (added) | parallel work | PDF opened and read in full |

## 5. Prior work

- Zenodo (sort=newest): "cyclic labelings" (0), "cyclic labeling" AND "complete graph" (0), "full twist"
  AND labelings (0), Williams AND "cyclic labelings" (0), "OWR/2026/2" (0), a combined Oberwolfach
  query (0), "reflection orderings" AND "noncrossing partition" (0), triangle AND "counterclockwise" AND
  edges AND labeling AND "complete graph" (1 hit): **Z. He, "Cyclic edge labels: enumeration, completion
  and local moves", 10.5281/zenodo.24807904, created 2026-12-04 01:53:18 UTC (version 1, concept
  24807903)**. Not listed in review/ZENODO-OVERLAPS.md. PDF read in full. It contains: the same
  used-set test and subset recurrence (its Theorem 2.1, backward form), |X_n| for n ≤ 7 with the same
  values and the remark that the source's K₆ count is 120 too small, the same endpoint-sum lower bound,
  and a completion test for arbitrary partial numerical labels by a subset DP (its Theorem 3.1, on the
  u unlabeled edges only, O(n(M+u)2^u)). It also contains what the entry does not: the upper bound
  |X_n|/M! ≤ (|X_k|/m_k!)^{M/m_k} via Hölder, polynomial criteria when the unlabeled edges form a
  matching or a triangle-free graph with one vacant interval, a reduction for relative-order
  constraints, a prefix example on K₇, and a proof that the local-move graph is disconnected on K₆.
  Only in the entry: |X₈| = 1,989,939,413,819,392.
- arXiv: Defant–Williams, arXiv:2608.06225 (6 Aug 2026), §5.3 reproduces the problem and the counts
  3, 48, 5150, 4,218,360; no recurrence or new values. Found by web search ("reflection orderings
  EL-shellings noncrossing partition lattice"); the arXiv API was rate-limited for further queries.
  Sferrazza–Williams poster (EL-shelling reflection orders): no counts.
- OEIS: 3,48,5150 / 3,48,5150,4218480 / 3,48,5150,4218360 — no results.

Classification PARALLEL-WORK (the Zenodo note is between 2 Dec 2026 and the release, and contains the
entry's results except the n = 8 value; it proves strictly more on Problem (2)).

## 6. Reproducibility

From the entry directory (g++ 13.3):
- `g++ -O2 -std=c++17 -o cl checks/cyclic_labelings.cpp; ./cl n` for n = 3..8 — exit 0, prints the
  table values; n = 7 < 1 s, n = 8 about 17–20 s, max RSS 268 MB (peak 1,854,451 states at level 14).
- `g++ -O2 -std=c++17 -o cll checks/cyclic_labelings_literal.cpp; ./cll` — exit 0 in 14 s, asserts
  n = 3..6.
Role MIXED: the table values are computational results (the n = 7, 8 values are only computational),
while the recurrence, completion test and lower bound are proved in the text. Added a Reproducibility
section with these commands; fixed a `Checks/` path typo.

## 7. Changes made

- cf35307 [Wave 53.2] Credit overlapping Zenodo note; add prior-work and replay sections
- 13451d1 [Wave 53.2] Define notation in prior-work note; record replay memory
- f117c2d [Wave 53.2] Credit Defant-Williams arXiv:2608.06225 section 5.3
- 209b0fd [Wave 53.2] Correct a remark in the prior-work note

## 8. Open gaps and coordinator requests

- Add Zenodo 10.5281/zenodo.24807904 (created 2026-12-04 01:53 UTC) to review/ZENODO-OVERLAPS.md for
  Wave 53.2 and run review/tools/overlap_notices.py for the "Independent overlapping work" notice.
- `catalog.tsv` credit column (currently empty): "Problem and n ≤ 5 counts: Williams, OWR 2/2026. The same recurrence, counts to n = 7, lower bound and completion test are in Z. He, Zenodo 10.5281/zenodo.24807904 (created 2026-12-04), which also proves more on Problem (2); only the n = 8 count is not there."
- Rank 243: the overlapping note covers everything except one computed value and proves strictly more;
  a lower rank would be reasonable.
