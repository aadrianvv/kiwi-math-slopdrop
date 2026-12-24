> **ID:** `Wave 33.1` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2024
> **Target / Source:** [Electronic Journal of Combinatorics, DOI 10.37236/13748, Conjecture 32](https://doi.org/10.37236/13748)
> **Verification Status:** ✅ `KiwiLean.Wave33_1.wave33_1_ranked_closure` proves both directions of the printed per-`n` equivalence fail, including the coprime-to-six witness, using actual permutation counts checked by `decide +kernel`. The strict two-module cold replay passed with 3 allowed-axiom reports. The separate sequence-level variant remains open as in the ranked claim. [Lean scope and replay](../../../formalization/WAVE33-1-SCOPE.md).
> **Scope & Prior-Work Credit:** Independent overlapping work: both directions of the printed Conjecture 32 were refuted by T. Newton, Zenodo 10.5281/zenodo.24876832 (5 Dec 2026), Theorem 1.1 (n = 3 for every σ when 3 divides i; n = 6, σ = 123, i = 4), and the n = 3 counterexample is also in Z. He, Zenodo 10.5281/zenodo.25033302 (10 Dec 2026). Retained: the witness n = 7, σ = 123, i = 7 with i coprime to 6, and the remark that the sequence-level variant is not decided.
> **Independent overlapping work.** This result was also obtained independently by Tony Newton ([Zenodo 10.5281/zenodo.24876832](https://doi.org/10.5281/zenodo.24876832)). The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication. The accompanying Lean 4 formalization is original to this project.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED (counterexamples correct and Lean-checked; the refutation was already in a December 2026 preprint, see Prior work) — [report](../../../review/reports/wave-33-1.md)

---

# The Archer–Laudone factor-of-three period equivalence is false

**Published Conjecture 32 resolved negatively** (Archer–Laudone, [Pattern Avoidance and the Fundamental Bijection](https://doi.org/10.37236/13748), Electron. J. Combin. 32(4) (2025) #P4.19, Conjecture 32, p. 22; Conjecture 5.10 of arXiv:2407.06338v1). The refutation itself was already posted by Newton (5 Dec 2026); see *Prior work and what is new*. This is not the previously addressed 132 simultaneous-avoidance enumeration (Conjecture 22) or the third-iterate 231/312 enumeration within Conjecture 28.

For a pattern σ and exponent k, let f_n^k(σ) count permutations avoiding σ and fixed by θ^k, where θ flattens the cycles written with their maxima first in increasing order of maxima. The conjecture asserts that for any i≥1, n≥1, and σ∈S3, the equality f_n^i(σ)=f_n^1(σ) is equivalent to f_n^{3i}(σ)=f_n^3(σ). (Printed: "Conjecture 32. For i ⩾ 1, n ⩾ 1 and σ ∈ S3, f_n^i(σ) = f_n^1(σ) if and only if f_n^{3i}(σ) = f_n^3(σ)." Only the initial permutation is required to avoid σ.)

**Statement.** (a) For n = 3, σ = 123, i = 3: f_3^3 ≠ f_3^1 but f_3^9 = f_3^3. (b) For n = 7, σ = 123, i = 7 (coprime to 6): f_7^7 = f_7^1 = 0 but f_7^{21} = 2 ≠ 0 = f_7^3. Hence both implications of the printed (fixed-n) equivalence fail, the second even for an exponent coprime to 6.

## Hand-checkable refutation

At n=3, θ has fixed points 123, 213, and 132, and the 3-cycle
    231 → 312 → 321 → 231.
All permutations except 123 avoid 123. Therefore, for σ=123 and i=3, f_3^1=2, f_3^3=5, and f_3^9=5. The left equality fails but the right holds. Every transition above follows by writing out at most two nontrivial cycles of a permutation of three letters.

## Even with i coprime to 6 the equivalence fails

At n=7, σ=123 and i=7, the four counts f^1,f^7,f^3,f^21 are respectively 0,0,0,2. Here the left equality holds and the right fails. For instance, the concatenation of the two decreasing runs 4321 and 765 avoids 123 and has exact θ-period 21. Its whole orbit is printed by the independent exact check. To verify the absence assertions and both counts, the accompanying exact replay enumerates every permutation of [7] and computes θ-returns by direct cycle walking; the inverse operation split at left-to-right maxima is checked for each input. A second C++ screen is reported to match the four counts (with a different iteration budget); it is not bundled. The minimal n=3 witness above does not depend on either program.

The underlying divisor obstruction is particularly transparent. A permutation of exact orbit length d contributes to f_n^k precisely when d divides k. Thus for gcd(i,3)=1, the new contributions going from f^3 to f^{3i} may include lengths 3d for d|i, d>1, even if none of those d occurs in the avoider set. The example uses d=7. For 3|i there is an obstruction in the other direction already at n=3.

## What is refuted, and what is not

The conjecture is refuted as printed, with n fixed together with i and σ (the same quantification as in Conjecture 31). The paper introduces it right after Question 30, which asks when f_n^i(σ)=f_n^j(σ) holds for all n≥1. The corresponding sequence-level variant, "f_n^i(σ)=f_n^1(σ) for all n if and only if f_n^{3i}(σ)=f_n^{3}(σ) for all n", is implied by the printed statement and is therefore weaker. It is **not** decided here: for both witnesses above, each side of that variant fails. For i=3 the left side fails at n=3 and the right side at n=6, where f_6^3(123)=1 and f_6^9(123)=4. For i=7 both sides fail at n=4, where (f^1,f^7,f^3,f^21)=(1,6,3,8). These counts come from `run(n, ks)` in the same replay.

## Prior work and what is new

- **The refutation is in a preprint of 5 December 2026.** T. Newton, *Periodic obstructions to pattern-avoiding fixed-point equivalences under the fundamental bijection*, Zenodo 10.5281/zenodo.24876832 (5 Dec 2026), Theorem 1.1: both implications of Conjecture 32 fail; at n = 3 the equivalence fails for every σ ∈ S3 exactly when 3 divides i (right side true, left false; this is witness (a)); at n = 6, σ = 123 it fails exactly for 4 divides i and gcd(i, 33915) = 1 (left true, right false; e.g. i = 4, with the period-12 avoider 265143); and among exponents coprime to 3 the least order with a failure is 6. Newton also states the divisibility criterion used informally above ("a permutation of exact orbit length d contributes to f_n^k precisely when d divides k"), with the failure sets described by divisibility antichains. The n = 3 counterexample is also in Z. He, *Return counts and a pointwise obstruction for the fundamental bijection*, Zenodo 10.5281/zenodo.25033302 (10 Dec 2026), which, like this file, notes that equality of whole counting sequences is not settled.
- **What this file adds.** The witness (b) with i = 7 coprime to 6 (Newton's coprime-to-3 failures at n = 6 all have 4 dividing i), the explicit 21-orbit of 4321765, and the observation that for both witnesses each side of the sequence-level variant fails, so they do not bear on it. The counts f_6^3(123) = 1 and f_6^9(123) = 4 quoted above agree with Newton's least-period table at n = 6.
- The other conjectures and questions of the paper (Conjecture 22, Conjectures 28–31, Questions 30 and 33) are not addressed here.

## Reproducibility

The ranked claim (both counterexamples) is checked in Lean ([`Wave33_1`](../../../formalization/KiwiLean/Wave33_1.lean): `pointwise_equivalence_fails`, `coprime_direction_fails`). Witness (a) is also checkable by hand. The Python replay is exhaustive over S_3 and S_7 (computation role: MIXED — witness (b) rests on the exhaustive count, now also kernel-checked in Lean):

- `python3 checks/check_fundamental_period_counterexample.py` — exit 0, about 3–7 s, standard library only; prints the period histograms for n = 3 and n = 7, the tuples `(2, 5, 5, 5)` and `(0, 0, 0, 2)`, and the 21-element orbit of 4321765.
- The n = 4 and n = 6 counts of the previous section come from `run(4, (1,7,3,21))` → `(1, 6, 3, 8)` and `run(6, (1,3,9))` → `(0, 1, 4)` in the same file (call them from a Python shell; they are not run by default).
