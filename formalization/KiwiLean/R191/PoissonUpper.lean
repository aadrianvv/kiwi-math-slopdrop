import KiwiLean.R191.PoissonTransfer
import KiwiLean.R191.BinomialUpper

/-!
# R191 (1): Poisson upper bounds for arbitrary convex bodies

The two estimates concern the actual mixture law of hull volume and face
numbers. They hold at every real intensity at least 32d, uniformly in K.
There are no wet-part or variance estimates among the hypotheses.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace KiwiLean.R191

variable {d i : ℕ} {K : Set (Ambient d)} {r : ℝ≥0}

/-- Uniform upper bound for the variance of ambient Poisson hull volume. -/
theorem poisson_volume_upper (hd : 2 ≤ d) (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : volume K = 1) (hr : 32 * (d:ℝ) ≤ (r:ℝ)) :
    variance id (poissonLaw (volume.restrict K) (hullVolume volume) r) ≤
      poissonFactor d 1 1 * (1/(r:ℝ)) * wetVolume K (1/r) := by
  have hr₀ : 0 < (r:ℝ) := by linarith [show 2 ≤ (d:ℝ) by exact_mod_cast hd]
  rw [poissonLaw_congr _ (hullVolume_eq_clipped_ae hK hc hvol) r]
  refine (poisson_variance_of_shellChange (a := 1) hd hK hc hvol hr zero_le_one
    (regular_clippedHullVolume volume hK.measurableSet (by simp [hvol]))
    (clippedHullVolume_bound hvol)
    (fun n hn => clippedShellChange (by omega) hK hc hvol (by omega))).trans_eq ?_
  rw [pow_one]
  field_simp

/-- Uniform upper bound for every face index, including lower-dimensional
realizations of the Poisson hull in the mixture. -/
theorem poisson_face_upper (hd : 2 ≤ d) (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : volume K = 1) (hr : 32 * (d:ℝ) ≤ (r:ℝ)) (hi : i < d) :
    variance id (poissonLaw (volume.restrict K) (hullFaceCount i) r) ≤
      poissonFactor d 0 (2^(d+1)) * (r:ℝ) * wetVolume K (1/r) := by
  simpa only [pow_zero,one_pow,div_one] using
    poisson_variance_of_shellChange (a := 0) hd hK hc hvol hr (by positivity : 0 ≤ (2:ℝ)^(d+1))
      (regular_hullFaceCount i) (fun _ y => hullFaceCount_le_two_pow i y)
      (fun _ hn => shellChange_hullFaceCount hK.measurableSet hvol (by omega) hi)

end KiwiLean.R191
