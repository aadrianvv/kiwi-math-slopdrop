import KiwiLean.R191.FaceLowerTransfer
import KiwiLean.R191.FaceGatePack

/-!
# R191: the wet-part variance conjecture for arbitrary convex bodies

The endpoint is `wet_part_variance`. Its statement `WetVarianceBounds d`
in `VarianceConjunction` is the full two-sided comparison (1) with a
common threshold and common positive constants. There is no lower-bound
or wet-comparison premise.

The binomial face lower estimate uses signed tests on the actual iid
sample. A finite cover by caps of mass 2/n and the common-cap operator
replace a bounded-overlap or packing hypothesis. Conditional variance
then supplies the Poisson lower estimate.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace KiwiLean.R191

/-- Uniform binomial lower bound for each face count. -/
theorem binomial_face_lower {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ K : Set (Ambient d),
      IsCompact K → Convex ℝ K → volume K = 1 → ∀ i : ℕ, i < d →
        c * n * wetVolume K (1/n) ≤
          variance (sample (hullFaceCount i) n) (iid (volume.restrict K) n) :=
  fixedFaceLower_of_pack hd (gateMass_pos d)
    (@exists_face_gate_pack d hd)

/-- Uniform Poisson lower bound for each face count at real intensity. -/
theorem poisson_face_lower {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ≥0 in atTop, ∀ K : Set (Ambient d),
      IsCompact K → Convex ℝ K → volume K = 1 → ∀ i : ℕ, i < d →
        c * (r:ℝ) * wetVolume K (1/r) ≤
          variance id (poissonLaw (volume.restrict K) (hullFaceCount i) r) :=
  poisson_face_lower_of_fixed hd (binomial_face_lower hd)

/-- **R191 (1)**: simultaneously in K, the sample size, the sampling model
and the face index. Volume variance is of order w(1/n)/n, and face-count
variance of order n w(1/n). -/
theorem wet_part_variance {d : ℕ} (hd : 2 ≤ d) : WetVarianceBounds d :=
  wet_variance_of_binomial_face_lower hd (binomial_face_lower hd)

end KiwiLean.R191
