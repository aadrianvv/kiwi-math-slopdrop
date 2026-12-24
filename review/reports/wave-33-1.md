---
id: Wave 33.1
rank: 144
path: results/enumerative-combinatorics/wave-33-1-archer-laudone-fundamental-period/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: PARALLEL-WORK — T. Newton, Zenodo 10.5281/zenodo.24876832 (5 Dec 2026), Thm 1.1 refutes both directions (n=3 all σ; n=6, σ=123, i=4); n=3 also Z. He, Zenodo 25033302 (10 Dec 2026)
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The two counterexamples to Archer–Laudone Conjecture 32 (n=3, i=3; n=7, i=7) are correct and Lean-checked, but both directions of the printed conjecture had already been refuted in Newton's Zenodo preprint of 5 Dec 2026 (n=3 also in He, 10 Dec); credit, statement and replay documentation added; only the i-coprime-to-6 witness is specific to the entry.
---

## 1. Statement reviewed

θ: write π in standard cycle form (largest element first in each cycle, cycles by increasing
maxima), erase parentheses. f_n^k(σ) = #{π ∈ Av_n(σ): θ^k(π) = π}. Claim: (a) n=3, σ=123, i=3:
f^3 = 5 ≠ 2 = f^1 while f^9 = f^3 = 5; (b) n=7, σ=123, i=7: f^1 = f^7 = 0, f^3 = 0, f^21 = 2.
So both implications of the printed per-n equivalence fail.
Source: Archer–Laudone, EJC 32(4) (2025) #P4.19, Conjecture 32 on p. 22 (PDF opened; θ defined in
§2 exactly as above; Conjecture 5.10 in arXiv:2407.06338v1), stated right after Question 30
(all-n equality) and Conjecture 31. The printed quantification is per n, as the entry says; the
entry correctly marks the sequence-level variant as undecided and shows its witnesses fail both
sides of it (recomputed: n=4 gives (1,6,3,8), n=6 gives f^3=1, f^9=4).
Lean (`formalization/KiwiLean/Wave33_1.lean`, statements read): `theta` follows x ↦ p[x] from
each cycle maximum, cycles in increasing order of maxima — matches the paper; `count n k` counts
123-avoiders fixed by θ^k; `pointwise_equivalence_fails : ¬ ∀ n ≥ 1, ∀ i ≥ 1, (count n i =
count n 1 ↔ count n (3*i) = count n 3)` (for σ = 123, enough to refute the ∀σ conjecture) and
`coprime_direction_fails : Coprime 7 6 ∧ count 7 7 = count 7 1 ∧ count 7 21 ≠ count 7 3`.
These are exactly the ranked claim; the ✅ badge and the SCOPES.md "Checked scope" are accurate.

## 2. Correctness

Basis Lean. Read the file for coherence; witness (a) rechecked by hand (θ fixes 123, 132, 213;
3-cycle 231 → 312 → 321). The "divisor obstruction" paragraph is a correct heuristic remark.

## 3. Edge cases and hypotheses

Only the initial permutation must avoid σ (paper's definition; also Newton's and He's reading).
n fixed in the conjecture; one σ suffices for a counterexample.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Archer–Laudone, EJC 32(4) P4.19 (2025), arXiv:2407.06338 | conjecture, θ | opened both PDFs; §2 definition and Conjecture 32/5.10 read |
| Newton, Zenodo 24876832 (added) | — (prior refutation) | TeX source opened: Theorem 1.1, §3, Table of least periods at n=6 (matches the replay histogram exactly) |
| He, Zenodo 25033302 (added) | — (n=3 refutation) | record description read in full |

Original "Novelty and checks" section (replaced): "The journal paper poses Conjecture 32
explicitly. Exact-number/source and related-keyword searches in public preprints and GitHub, Davis
and Omega/trureturing registries located related earlier work on Conjecture 22 and k=3 of
Conjecture 28, not a prior resolution of Conjecture 32. The internal search by both source
identifiers, title words and conjecture number found no previous instance. Conjectures 28–31 and
Question 33 are not claimed solved here. This is a complete but small counterexample result, not a
broad new enumeration." The "related earlier work" and the "Davis and Omega/trureturing
registries" could not be identified (no reference given). There was no Scope & Prior-Work Credit
header line; one was added.

## 5. Prior work

Zenodo API: `"fundamental bijection"` (4 hits: **Newton 2026-12-05**, **He 2026-12-10**, two
unrelated), `"Archer" "Laudone"` (He 25033302 and He 25064062 "Pattern avoidance with cycles of
length at most three", plus noise), `"fundamental bijection" pattern avoidance conjecture`
(noise), `10.37236/13748` (0). arXiv API by date: `abs:"fundamental bijection"` (8; Laudone
2505.05651, Berman–Tenner, Petrov — none on Conjecture 32), `all:"fundamental bijection" AND
all:pattern`, `au:Archer AND au:Laudone` (8 papers by the authors through 2610.02489; none returns
to Conjecture 32), `abs:"Archer and Laudone"` (arrow-pattern papers, unrelated).
Newton's Theorem 1.1 refutes both directions, with the n=3 witness for every σ and the n=6,
σ=123 classification (4 ∣ i, gcd(i,33915)=1); the entry's witness (a) is Newton's (1), and
Newton's (2) refutes the other direction at a smaller n. Newton predates the repository's initial
release (9 Dec 2026). Classification KNOWN-RESULT. Specific to the entry: an exponent coprime to 6
(i=7 at n=7); this is a minor refinement.

## 6. Reproducibility

Lean closure: `formalization/KiwiLean/Wave33_1Closure.lean` packages both printed-direction counterexamples and the coprime-to-six witness. `formalization/replays/check-wave33-1.sh` rebuilds both modules from empty local oleans with warnings as errors and `--error=hasSorry`, using `decide +kernel` for every finite count; all 3 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. See `formalization/WAVE33-1-SCOPE.md`.

`python3 checks/check_fundamental_period_counterexample.py` → exit 0, 2.5 s (baseline 6.7 s, same
output). Code read: exhaustive over S_3 and S_7, cycle-walking θ, inverse checked on every input,
counts by least-period divisibility — tests the stated claim. Witness (b) rests on exhaustive
enumeration (computation role MIXED: (a) by hand, (b) by computation, now also kernel-checked in
Lean). The text's "independently written C++ screen" is not bundled; now flagged. Added a
Reproducibility section with commands for the n=4 and n=6 side counts.

## 7. Changes made

- c56702b [Wave 33.1] Credit Newton's December 2026 refutation of Conjecture 32; state the witnesses
- 81f2bb7 [Wave 33.1] Document the Lean coverage and the exhaustive replay

## 8. Open gaps and coordinator requests

No gap; no Lean mismatch. Requests:
- `catalog.tsv` credit column: "Known result: both directions of the printed Conjecture 32 refuted by T. Newton, Zenodo 10.5281/zenodo.24876832 (5 Dec 2026), Thm 1.1 (n=3 for every σ when 3 divides i; n=6, σ=123, i=4); the n=3 counterexample also in Z. He, Zenodo 10.5281/zenodo.25033302 (10 Dec 2026). Retained: a witness with i coprime to 6 (n=7, i=7)."
- `catalog.tsv` scope / `RANKING.md` blurb: "Archer–Laudone Conjecture 32 is false as printed (per-n statement), in both directions — already refuted by Newton (Zenodo, 5 Dec 2026); adds a witness with exponent coprime to 6; the all-n variant is not decided."
- Rank 144 looks too high for a counterexample already posted before the repository's release; suggest moving it down with the other KNOWN-RESULT entries.
- Possibly relevant to other entries: Newton's note also reduces Conjecture 31 (powers of two) to indecomposables and verifies it for n ≤ 12; He's 25033302 answers Archer–Laudone's final question (counts of θ^k-fixed permutations) by a subset recurrence; He's 25064062 is on Archer–Laudone-type cycles. Any entry on Conjectures 22, 28–31 or Question 33 of this paper should be checked against them.
