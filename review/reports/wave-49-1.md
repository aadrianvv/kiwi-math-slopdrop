---
id: Wave 49.1
rank: 77
path: self-posed/wave-49-1-coloopless-paving-extremal-bases/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — Merino–Noble–Ramírez-Ibáñez–Villarroel (arXiv:1008.2031) bound coloopless paving bases and report the rank-3/6-element minimum 15; Lowen (MO answer 512226) settles the coloops-allowed case
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The two-outside-point reduction (r ≥ 3, N ≥ 8r²) to the constant-weight packing number and the rank-3 bound (N−1)(N−3) for N ≥ 5 are correct; fixes were to the prior-work credit (answer id mislabelled as a question, wrong section for the order-six value, unnamed classical ingredients).
---

## 1. Statement reviewed

For r ≥ 3 and N ≥ 8r², the minimum number of bases of a coloopless rank-r paving matroid on N
elements is 2C(N−2,r−1) + C(N−2,r−2) − P(N−2,r−2), with P(h,k) the largest family of k-subsets of
an h-set pairwise meeting in ≤ k−2 points (= A(h,4,k); P(h,1) = 1); minimizers are exactly: a
hyperplane H with |E∖H| = 2 and the other r-circuit-hyperplanes {x,y} ∪ B for B in a maximum
packing. For r = 3 the minimum is (N−1)(N−3) for every N ≥ 5, with a unique minimizer; and for a
prescribed largest line h ≥ s+1 the bound s(h−1)(N−1)/2 is sharp with a described extremizer.
Source: MO 412516 (Shahab, 2021, fetched): "Is there any lower bound for the number of bases of
[a paving matroid]?" — answered (coloops allowed) by Lowen, answer 512226 (June 2026, fetched):
≥ C(n−1,r−1), equality only for U_{r−1,n−1} ⊕ U_{1,1}. The entry is a self-posed coloopless
follow-up; header and scope line describe it accurately (after the 512226 relabelling).

## 2. Correctness

Read in full: hyperplane geometry; both general bounds (recomputed: bases ≥ C(N,r) −
((h−r+1)/r)C(N,r−1) = (s/r)C(N,r−1)); the s ≥ 2r and 3 ≤ s < 2r eliminations (re-derived the ratio
estimate: (r−1)(2r−3) < (8r²−r)/4 ⇔ 19r/4 > 3, and D/C(N−2,r−1) = 2 + (r−1)/(N−r)); the s = 2
reduction (a nonbasis with both outside points spans a hyperplane F ≠ H with |F ∩ H| ≤ r−2, so
F is the r-set itself); the converse construction (exchange argument and extension of
(r−1)-sets checked; coloopless since every hyperplane has size ≤ max(N−2, r)); the rank-3 count
(s·C(h,2) + C(s,2)(h−1) = s(h−1)(N−1)/2; s(N−s−1) − 2(N−3) = (s−2)(h−3); uniform case
C(N,3) > (N−1)(N−3) since N²−8N+18 > 0); equality analysis and the fixed-line refinement. All OK.
Quick numerical cross-check (not bundled): for 3 ≤ r ≤ 8, 8r² ≤ N < 8r²+40 and every s ≥ 3, the
larger of the two exact lower bounds exceeds D (0 violations); rank-3 inequality checked for
N < 60. Consistency: D − P(N−2,1) at r = 3 equals (N−1)(N−3); N = 6 gives 15, matching Merino et
al.'s enumeration.

## 3. Edge cases and hypotheses

N = 4, r = 3: only U_{3,4} (4 bases), formula would give 3 — correctly excluded (N ≥ 5). r = 3 in the
general theorem uses P(h,1) = 1 (one packed singleton), consistent with the rank-3 section. r = 4:
P(h,2) = ⌊h/2⌋ (matching). The threshold 8r² is a sufficient condition from the crude estimate;
no claim below it except r = 3.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 412516 (Shahab 2021) | source question | opened (API) |
| Lowen, MO answer 512226 (2026) | coloops-allowed bound | opened (API); statement as summarized |
| Merino et al., arXiv:1008.2031 | Thm 3.8 bound, §5, §6 order-six minimum 15, Prop. 4.7 m-partitions | opened, §§3–6 read. Original text said "Sections 3 and 5 … note the rank-three order-six minimum of 15" — the 15 is in §6 (Conclusion); corrected |
| constant-weight codes A(h,4,k) | identification of P | definition check only |

## 5. Prior work

Queries: web search "minimum number of bases coloopless paving matroid rank r n elements lower
bound tight"; Semantic Scholar citations of arXiv:1008.2031 (37 entries, titles scanned; abstracts
of 2609.17446, 2509.11460, 1906.04931 read — Stanley-conjecture and construction papers, no exact
minimum); MO 412516 answers. Closest: Merino et al. (non-tight lower bound g(r,n) ≥ f(r,n−r);
"we have not been able to find tight bounds"), Lowen's coloops-allowed theorem. `NO-EARLIER-MATCH`.

## 6. Reproducibility

No computation in the proof; none bundled; none added (the numerical cross-check above is
recorded here only). Added a one-line Reproducibility section.

## 7. Changes made

- 8f57cd0 [Wave 49.1] Fix prior-work credit: Lowen answer link, Merino et al. sections, code identification
- (this commit) [Wave 49.1] Add review report — campaign header line

## 8. Open gaps and coordinator requests

None. `catalog.tsv` scope/credit column replacement: "Coloopless fixed-rank theorem for N >= 8r^2
(r >= 3) and rank 3 (N >= 5); coloops-allowed bound (Lowen, MO answer 512226, 2026) and Merino et
al. small cases credited." Rank 77 looks reasonable.
