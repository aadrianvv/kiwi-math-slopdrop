# makai-low — STATUS

AI-generated research draft, not peer reviewed. Follow-up to [../makai](../makai/PROOF.md). Proofs: [PROOF.md](PROOF.md). Exact checks: `python3 verify_strict.py`, `python3 check2.py`.
Notation: W = Σ 2^{−codim}; N(k,t), N_s(k,t) = largest antipodal / strictly antipodal families of k-simplices in R^{k+t}.

| Part | Verdict |
|---|---|
| (A) N(k,3) = 8? | **Partial.** Proved: W ≤ 1 for all antipodal mixed families in R³ (so no counterexample by the mechanism from R³); N(k,t) bounded in terms of t alone. Open: N(k,3) = 8, in either direction. |
| (B) N(1,t) = 2^t, t ≥ 3? | **Not solved.** Proved: 8 strictly antipodal segments in R⁴ (exact integers). |
| (C) strict version | **Solved (disproved):** N_s(k,t) > 2^t for k ≥ 21, t ≥ 36; ratio unbounded. Open for k ≤ 20 and for t ≤ 35. |
| (D) constants | **Partial.** t = 4 is the first dimension with a mixed family of weight > 1. lim (sup_k N(k,t))^{1/t} ≥ 2.04747…, also strictly. No upper bound for the limit. |

## Why the converse reduction in (A) fails
Dividing by the common kernel of all functionals turns k-simplices of codimension 3 into sets of codimension 3 in R^{dim ΣV_i^⊥}, and this dimension can exceed 3 (it is 4 for the 8 segments of Theorem 4, 5 in other numerical
examples). So Theorem 1 says nothing about such families. The three-dimensional spaces V_i^⊥ meet pairwise in at least a line; families of planes in projective space that meet pairwise are classified (Morin), which may be a way in; not tried.

## Numerical evidence (floating point, proves nothing)
Tools: `../makai/explore_ranks.cpp` (tensor with slices of given ranks t_i, all other entries in [dl,1−dl]); `explore_weak.cpp` (new: *non-strict* families whose members have real size eps, so ties are allowed; finds cube-type
families at once, unlike the strict search); `explore_squeeze.cpp` (new: starts from a strict solution and drives the last rank of one slice to zero); a sequential linear program that maximises the smallest margin.
* Calibration of `explore_weak`: 4 segments in R³, 3 segments + 2 points, 2 segments + 4 points: found in most runs. 5 segments, 3+3: never (consistent with Theorem 1).
* (A) 9 triangles in R⁵, non-strict: none (46 runs at eps 0.1, 233 at 0.03, 163 at 0.003; best residuals 1e−5, 6e−7, 2e−7). Nine slices of rank 3, strict: squeezing from 3⁸,4 always stops far from rank 3.
* (B) 9 segments, or 8 segments + 1 point, in R⁴, non-strict: none (about 110 runs each at eps 0.1; 77 and 252 runs at 0.003), while 8 segments were found in 39 of 99 runs at eps 0.1. Strict: adding a point to the 8-segment family of Theorem 4 and maximising the
  margin (about 10 minutes) gives margins tending to 0 from below, best −9e−9; no positive value. Three independent 8-segment solutions climb to the same best margin 0.00124, so that configuration may be unique.
  Caution: these searches are weak for small margins. The 7-set family of ../makai was also *not* found by `explore_weak` (about 100 runs at each of eps 0.03, 0.01, 0.003, 0.001). R⁵ was not searched seriously.
* (D) Strict tensors with W > 1 found besides 2,2,3,3,3,3,4 (codimensions): 3⁸,5 (W = 33/32, ambient R⁵), 2,3⁶,5 (33/32), and, by squeezing 3⁸,5 with margin 5e−5, **3⁸,4 (W = 17/16): eight 2-dimensional sets and one segment in R⁵**.
  Not rationalised, not used in PROOF.md. In it four of the planes share (numerically) one direction u, the other four and the segment share another direction w; modulo ⟨u,w⟩ one sees 4+4 segments and a point in R³. Not found: 2,2,3,3,3,3,5,5; 2,2,3,3,3,3,6,6; 3⁸,8 (one minute each, margin 2e−4); 4¹⁴ and 4¹⁶ at margin 1e−3 (4¹² was found).

## Dead ends
* Sign-type argument for 2 skew segments + 5 points in R³ (at most one point per type): false; A = [0,.1]×0×0, B = 0×[0,.1]×1, q = (.5,.6,.3), q′ = (.6,.5,.7) are antipodal with q, q′ of the same type. The classification of 7-point antipodal sets replaced it.
* Volume packing for segments: extending a segment A to the longest chord of the slab body P on its line gives vol ½(P+A) = (1+x)·vol(P)/8 with x = |A|·area(P|A^⊥)/vol P, and x ≥ 1 fails for short chords.
* Products alone cannot settle k = 1: in a product of families of total dimension ≤ 1 all factors but one contribute only points, and a family with W ≤ 1 and only points and segments gives nothing above 2^t.
* Strictness without an extra dimension: a word family with a fixed total dimension is strict, but loses a factor of order √r; it first exceeds 2^t at r = 37 blocks (k = 52, t = 96). One extra dimension costs only the factor 2 (r = 12).

## Suggested next steps
(B) look for a structured family in R⁵ or R⁶ (segments in a few parallel classes, as in the 3⁸,4 example); (A) Morin's classification; (C) smaller k, by a base family with larger W.
