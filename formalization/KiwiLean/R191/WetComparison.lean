import KiwiLean.R191.WetScaling
import KiwiLean.R191.WetLower

/-!
# R191 (2): uniform wet scale bounds

The upper comparison follows from the common-cap operator tested against
two different wet sets. Its pointwise input comes from a nested subcap of
prescribed volume. The lower bound is the one-cap estimate.
-/

set_option autoImplicit false
open MeasureTheory Set

namespace KiwiLean.R191

variable {d : ℕ} {K : Set (Ambient d)} {s t m : ℝ}

theorem wetVolume_lower (hd : 0 < d) (hK : IsCompact K) (hvol : volume K = 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : t ≤ wetVolume K t := by
  have hr : volume.real K = 1 := by simp [Measure.real_def,hvol]
  exact le_wetPart_volume volume (by rwa [finrank_euclideanSpace_fin]) hK
    ⟨ht, ht'.trans_eq hr.symm⟩

theorem wetVolume_quadratic (hd : 0 < d) (hK : IsCompact K) (hc : Convex ℝ K)
    (hs : 0 < s) (hsK : s ≤ volume.real K) (hst : s ≤ t) :
    wetVolume K t ≤ wetFactor d * (t/s)^2 * wetVolume K s := by
  refine wetVolume_comparison_of_partners hd hK hc hs hst ?_
  intro x hx
  exact le_capPartners_inter_wetPart volume (by rwa [finrank_euclideanSpace_fin]) hK
    ⟨hs.le,hsK⟩ hx

theorem wetComparison_auto (hd : 2 ≤ d) (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : volume K = 1) (hm : 1 ≤ m) : WetComparison K m (wetFactor d) := by
  have hm' := zero_lt_one.trans_le hm
  have hr : volume.real K = 1 := by simp [Measure.real_def,hvol]
  have hs : 1/m ∈ Icc 0 (volume.real K) :=
    ⟨(one_div_pos.mpr hm').le,((div_le_one hm').mpr hm).trans_eq hr.symm⟩
  refine wetComparison_of_partners hd hK hc hm ?_
  intro r _ x hx
  exact le_capPartners_inter_wetPart volume (by rw [finrank_euclideanSpace_fin]; omega) hK hs hx

#print axioms wetComparison_auto

end KiwiLean.R191
