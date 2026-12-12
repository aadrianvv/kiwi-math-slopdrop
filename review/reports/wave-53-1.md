---
id: Wave 53.1
rank: 82
path: results/enumerative-combinatorics/wave-53-1-chapuy-word-trees/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: PARALLEL-WORK — He, "Exact enumeration of Chapuy's w-trees for arbitrary words", Zenodo 24797658 (3 Dec 2026): same reduction and joint cycle polynomial; singleton-letter closed forms Ferudun (Zenodo 23678591, Oct 2026)
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The inclusion–exclusion/partition formula for the number of W-trees is correct, but it is a finite super-exponential sum rather than a closed form, and the same reduction (with the same companion cycle-count polynomial) was posted by He on 3 Dec 2026; scope line and credit rewritten.
---

## 1. Statement reviewed

For n ≥ 1 and a nonempty word W over {A,B}, with F the map following the letters of W left to
right, the number of pairs A, B : [n] → [n] for which F has exactly one cyclic point equals
n Σ_{r<n} C(n−1,r) Σ_{λ⊢r} (r!/z_λ)(−1)^{ℓ(λ)} E_{n,W}(λ), where E sums (n−m)_{b−m} n^{2n−d}
over consistent set partitions of the positions of m = r+1 anchored chains; plus the analogous
joint cycle-count polynomial. Source: Chapuy, OWR 2/2026, §4 "Counting w-trees" (pp. 145–146,
opened): "Can one do exact enumeration of w-trees? … an exact formula, or even a recurrence
formula or functional equation … even for the simplest word W = AB I can't do anything!"; the
total-variation question is separate (entry says so). Chapuy composes right to left
(w = w1∘…∘wk); the entry's left-to-right convention is handled by reversing the word (now said
explicitly). The entry's answer is a finite inclusion–exclusion sum whose number of terms grows
super-exponentially; it is an exact expression but not a closed form, recurrence or functional
equation. The old scope line ("Arbitrary nonempty two-letter word for Chapuy … Problem 4")
overstated this; rewritten.

## 2. Correctness

Read in full: the inclusion–exclusion (distinct cycles of a function are disjoint or cannot
co-occur; Σ_{S⊆cycles}(−1)^{|S|} isolates "no other cycle"; label choice C(n−1,r)·r!/z_λ; symmetry
over the root gives the factor n); the partition count (anchors distinct, free blocks injected in
(n−m)_{b−m} ways, condition 2 = well-definedness, d forced entries, n^{2n−d} completions; the
equality partition is unique, so no double counting); the companion formula (expanding
∏(1+(u_j−1)) per cycle). Read the code: restricted-growth enumeration of the equality partition,
last step forced to τ(i), falling factorial as `prod(range(n-b+1,n-m+1))`. Independent cross-check:
Ferudun's T_AAB(n) = (3n³−3n²−n+2)n^{2n−4} gives 477 (n = 3) and 36352 (n = 4), matching the replay.

## 3. Edge cases and hypotheses

n = 1 (all counts 1); W = A (Cayley: count n^{n−1}·n = n^n, e.g. 16384 = 4^7 at n = 4 since B is
free); non-primitive words (ABAB = AB counts, as Chapuy's remark predicts); r = 0 term (λ empty).

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Chapuy, OWR 2/2026 §4, doi 10.4171/OWR/2026/2 | source question | opened (PDF), §4 read |
| Ferudun, Zenodo 23678591 (27 Oct 2026) | singleton-letter/AB closed forms | record and abstract read; AAB formula agrees with the replay |
| He, Zenodo 24797658 (3 Dec 2026) | added: same result | record description read in full |
| Chapuy–Perarnau arXiv:2207.14108; arXiv:2603.28936 §6.1 Lemma 37 | added: origin of w-trees; trajectory exposure | 2207.14108 opened (intro); 2603.28936 metadata and He's pointer only |
| "separate literal C++ replay at n = 5" | claimed check | not in the repository; flagged in the proof |

## 5. Prior work

Queries: Zenodo API `"word trees" OR "w-trees" OR OWR-14299904-011`; arXiv API `all:"synchronizing
word" AND all:random AND all:automata`; web search for the OWR problem. Found He (Zenodo, 3 Dec
2026): for every word, the same inclusion–exclusion over marked cycles, trajectory revelation with
a shared transition table, falling factorial for fresh symbols, n^{2n−e} completions,
n-independent reusable coefficients, the target count as ∂Z/∂t₁ at t = −1, and the full joint
cycle-count polynomial — i.e. both formulas of this entry. Classification KNOWN-RESULT; the
repository does not record whether this entry predates 3 Dec 2026 (it credits Ferudun, Oct 2026,
not He; the repository publication commit is 10 Dec 2026). Both are unrefereed.

## 6. Reproducibility

`python3 …/checks/word_trees.py`: exit 0 in 4.8 s (baseline 24.3 s), brute-force agreement for
n ≤ 4 on eight words, AB closed form, n = 5, 6 values as stated. SANITY-ONLY. The C++ replay
mentioned in the text is not bundled. Added a Reproducibility section.

## 7. Changes made

- ea95cdd [Wave 53.1] Credit He 2026 and Ferudun, restate scope, add replay section
- (this commit) [Wave 53.1] Add review report

## 8. Open gaps and coordinator requests

- `catalog.tsv` credit column: "Exact finite inclusion–exclusion expression for every two-letter word in Chapuy OWR 2026 Problem 4 (not a closed form/recurrence); the same reduction and joint cycle polynomial are in He (Zenodo 24797658, 3 Dec 2026); singleton-letter closed forms incl. AB: Ferudun (Zenodo 23678591, Oct 2026); total variation unclaimed."
- `RANKING.md` blurb: "Chapuy's w-tree counting question — exact inclusion–exclusion expression for arbitrary words (same reduction as He, Dec 2026)."
- Rank 82 looks too high: the result is a standard inclusion–exclusion reduction that does not give the formula/recurrence the source hopes for, and it is also in He (2026).
- `ARCHIVE-REQUESTS.md`: the "separate literal C++ replay at n = 5" (AABB, AABAB) is described but not bundled.
