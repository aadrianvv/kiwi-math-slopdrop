> **ID:** `Wave 33.1` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2024
> **Target / Source:** [Electronic Journal of Combinatorics, DOI 10.37236/13748, Conjecture 32](https://doi.org/10.37236/13748)
> **Verification Status:** ✅ Lean 4 checked. Both directions of the printed pointwise equivalence fail; the weaker sequence-level variant remains open as in the ranked claim. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.

---

# The Archer–Laudone factor-of-three period equivalence is false

**Published Conjecture 32 resolved negatively** (Archer–Laudone, [Pattern Avoidance and the Fundamental Bijection](https://doi.org/10.37236/13748), 2025). This is not the previously addressed 132 simultaneous-avoidance enumeration (Conjecture 22) or the third-iterate 231/312 enumeration within Conjecture 28.

For a pattern σ and exponent k, let f_n^k(σ) count permutations avoiding σ and fixed by θ^k, where θ flattens the cycles written with their maxima first in increasing order of maxima. The conjecture asserts that for any i≥1, n≥1, and σ∈S3, the equality f_n^i(σ)=f_n^1(σ) is equivalent to f_n^{3i}(σ)=f_n^3(σ).

## Hand-checkable refutation

At n=3, θ has fixed points 123, 213, and 132, and the 3-cycle
    231 → 312 → 321 → 231.
All permutations except 123 avoid 123. Therefore, for σ=123 and i=3, f_3^1=2, f_3^3=5, and f_3^9=5. The left equality fails but the right holds. Every transition above follows by writing out at most two nontrivial cycles of a permutation of three letters.

## Even with i coprime to 6 the equivalence fails

At n=7, σ=123 and i=7, the four counts f^1,f^7,f^3,f^21 are respectively 0,0,0,2. Here the left equality holds and the right fails. For instance, the concatenation of the two decreasing runs 4321 and 765 avoids 123 and has exact θ-period 21. Its whole orbit is printed by the independent exact check. To verify the absence assertions and both counts, the accompanying exact replay enumerates every permutation of [7] and computes θ-returns by direct cycle walking; the inverse operation split at left-to-right maxima is checked for each input. A second, independently written C++ screen matches the four counts (with a different iteration budget). The minimal n=3 witness above does not depend on either program.

The underlying divisor obstruction is particularly transparent. A permutation of exact orbit length d contributes to f_n^k precisely when d divides k. Thus for gcd(i,3)=1, the new contributions going from f^3 to f^{3i} may include lengths 3d for d|i, d>1, even if none of those d occurs in the avoider set. The example uses d=7. For 3|i there is an obstruction in the other direction already at n=3.

## What is refuted, and what is not

The conjecture is refuted as printed, with n fixed together with i and σ (the same quantification as in Conjecture 31). The paper introduces it right after Question 30, which asks when f_n^i(σ)=f_n^j(σ) holds for all n≥1. The corresponding sequence-level variant, "f_n^i(σ)=f_n^1(σ) for all n if and only if f_n^{3i}(σ)=f_n^{3}(σ) for all n", is implied by the printed statement and is therefore weaker. It is **not** decided here: for both witnesses above, each side of that variant fails. For i=3 the left side fails at n=3 and the right side at n=6, where f_6^3(123)=1 and f_6^9(123)=4. For i=7 both sides fail at n=4, where (f^1,f^7,f^3,f^21)=(1,6,3,8). These counts come from `run(n, ks)` in the same replay.

## Novelty and checks

The journal paper poses Conjecture 32 explicitly. Exact-number/source and related-keyword searches in public preprints and GitHub, Davis and Omega/trureturing registries located related earlier work on Conjecture 22 and k=3 of Conjecture 28, not a prior resolution of Conjecture 32. The internal search by both source identifiers, title words and conjecture number found no previous instance. Conjectures 28–31 and Question 33 are not claimed solved here. This is a complete but small counterexample result, not a broad new enumeration.
