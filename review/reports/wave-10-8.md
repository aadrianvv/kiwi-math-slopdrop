---
id: Wave 10.8
rank: 242
path: results/enumerative-combinatorics/wave-10-8-ternary-composition-levels-no-pop/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — binary analogue is YWZ §4 (A045925); ternary level sequence not in OEIS
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: No single finite POP has avoider counts equal to the marked-level counts of compositions into parts 1,2,3 under any additive size shift, because the shift is forced to be 1, the POP to have four elements, and 14 avoiders at length four would need a four-element poset with 10 linear extensions; all small facts were recomputed.
---

## 1. Statement reviewed

L_m = number of pairs (composition of m into parts in {1,2,3}, one marked level), where a level is a
pair of consecutive equal parts (YWZ Definition 4.3, extended to threes). Claim: there is no pair
(P, c), P a finite POP and c ∈ ℤ, with |Av_n(P)| = L_{n+c} for all n ≥ 1 (L_m = 0 for m ≤ 1).

Source: Yap–Wehlau–Zaguia, Electron. J. Combin. 28(3) (2021) #P3.18, §8 "Further work", question 2
(page 40 of the published PDF; opened): "Is there a POP whose avoidance set is in bijection with the
levels in compositions of ones, twos and threes?" The source does not fix a size convention; the
binary theorem uses compositions of n+1 for permutations of length n. The entry reads "in bijection"
as size-preserving up to an additive shift, which is the natural reading for an enumerative question,
and says explicitly that families of POPs and ungraded bijections are not covered. The negative answer
under that reading is a full answer. Catalog/ranking blurb matches. No Lean badge.

## 2. Correctness

Read in full (one page). Checks:
- L_m: recomputed by brute force over compositions and from the stated generating function
  (x²+x⁴+x⁶)/(1−x−x²−x³)²: 0, 0, 1, 2, 6, 14, 32, 70, 149, 312, 643, 1310, 2644 (m = 0..12), both
  methods agree; the worked count 12 + 2 = 14 at m = 5 ✓.
- Strict increase for m ≥ 2 (prepend a part 1; the all-ones composition with first pair marked is
  missed) ✓. Hence L_{1+c} = 1 forces c = 1 for any POP of size ≥ 2; a size-1 POP has no avoiders ✓.
- With c = 1: counts 1, 2, 6 at n = 1, 2, 3 force size ≥ 4 (a k-element POP is contained in at least
  one k-permutation); 14 < 24 at n = 4 forces size ≤ 4 ✓. At n = k the containing permutations are
  exactly the linear extensions (one choice of positions) ✓, so 10 linear extensions would be needed.
- Linear extensions of 4-element posets: I enumerated all 219 labelled posets on 4 elements; the
  attained counts are {1, 2, 3, 4, 5, 6, 8, 12, 24}; 10 is not attained ✓. The text's case argument
  (0 relations: 24; 1: 12; ≥ 2 distinct relations: disjoint 6, chain 4, fork 8, monotone decrease) is
  also correct.

## 3. Edge cases and hypotheses

Negative c and c = 0 give L_{1+c} = 0 ≠ 1 ✓. The theorem needs the identity only for n ≤ 4, so it
also excludes any POP matching merely the first four values. Not covered (and not claimed): finite
families of POPs, non-additive reindexing.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Yap–Wehlau–Zaguia, EJC 28(3) P3.18 (arXiv:2101.12061) | question; binary size convention (Def. 4.3, §4.2, Table 4) | opened arXiv v1 and published PDF; §8 Q2 on p. 40 |
| Gao–Kitaev, arXiv:1903.08946 | A045925 observation (credit only) | located via YWZ and arXiv listing; not reread |

## 5. Prior work

- OEIS: "1,2,6,14,32,70,149,312" and "2,6,14,32,70,149,312": no results (the ternary level sequence is
  not in the OEIS); binary analogue A045925.
- arXiv API was rate-limited during this review; instead web searches (2 queries: the question's
  wording; recent POP papers) and direct reads: Kitaev's POP survey (old version, no mention),
  Biswas–Shankar–Sivasubramanian arXiv:2510.18761 (Oct 2025; no mention of levels or YWZ's
  questions). No work answering YWZ §8 Q2 was found.
- Zenodo (sort=newest): "partially ordered pattern" AND compositions (0), "partially ordered patterns"
  AND levels (1, Kitaev et al. 2023, unrelated), "2101.12061" (0), Yap AND Wehlau AND Zaguia (0),
  "marked levels" (3, unrelated), "ternary compositions" AND levels (0), "partially ordered pattern"
  (1: Z. He 25066846, the Wave 56.1 candidate, unrelated here), He AND "partially ordered" AND
  permutations (5, none on levels; one record, 25123360, created 2026-12-12 12:03 UTC, is on a
  different POP). review/ZENODO-OVERLAPS.md has no row for this ID.

Classification NO-EARLIER-MATCH (negative search result).

## 6. Reproducibility

No bundled computation; the proof's numerical facts are hand-checkable and were all recomputed by me
(scratch script, < 1 s). Nothing added to the entry.

## 7. Changes made

- 46573ce [Wave 10.8] Add prior-work section and campaign header

## 8. Open gaps and coordinator requests

None. `catalog.tsv` credit column (currently empty): "Question: Yap–Wehlau–Zaguia §8 Q2; binary bijection (A045925) is theirs. New: negative answer for a single POP under any additive shift."
Rank 242: the argument is short and elementary; the rank is not too low.
