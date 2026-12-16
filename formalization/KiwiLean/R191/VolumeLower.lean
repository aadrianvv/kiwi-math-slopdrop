import KiwiLean.R191.VarianceProjection
import KiwiLean.R191.PoissonTransfer
import KiwiLean.R191.VolumeVariance

/-!
# R191: lower bound for hull volume from separated expected gains

Use a one-coordinate projection, not an independence assumption on
different caps. The local hypotheses compare the expected gain of adding
a wet point to the expected gain in a region of fixed positive volume.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory

namespace KiwiLean.R191

variable {d n : ℕ} {K : Set (Ambient d)} {a b : ℝ}

/-- The two local bounds suffice at the old sample size n; monotonicity
then puts the wet threshold at 1/(n+1), the scale of the variance. -/
theorem binomial_volume_lower_of_gains (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : volume K = 1) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hwet : ∀ x ∈ wetPart volume K (1/n), a/(n:ℝ) ≤
      meanGain (volume.restrict K) (clippedHullVolume volume K) n x)
    (hdeep : ∃ B : Set (Ambient d), B ⊆ K ∧ MeasurableSet B ∧ b ≤ volume.real B ∧
      ∀ x ∈ B, meanGain (volume.restrict K) (clippedHullVolume volume K) n x ≤ (a/2)/(n:ℝ)) :
    b * (a/4)^2 * (1/((n:ℝ)+1)) * wetVolume K (1/((n:ℝ)+1)) ≤
      variance (sample (hullVolume volume) (n+1)) (iid (volume.restrict K) (n+1)) := by
  let : IsProbabilityMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ,hvol]⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨B,hBK,hB,hbB,hdeep'⟩ := hdeep
  have hreg := regular_clippedHullVolume volume hK.measurableSet (by simp [hvol])
  have hw := (isClosed_wetPart volume hK.isClosed (1/n)).measurableSet
  have hv := variance_lower_of_gaps (volume.restrict K) (hreg (n+1)) (hreg n) hw hB
    (div_le_div_of_nonneg_right (by linarith : a/2 ≤ a) hn'.le) hwet hdeep'
  rw [measureReal_restrict_apply hw,Set.inter_eq_left.mpr (wetPart_subset volume K _),
    measureReal_restrict_apply hB, Set.inter_eq_left.mpr hBK] at hv
  rw [variance_congr (hullVolume_eq_clipped_ae hK hc hvol (n+1))]
  have hmono := wetVolume_mono hvol
    (one_div_le_one_div_of_le hn' (by linarith : (n:ℝ) ≤ (n:ℝ)+1))
  have hW : 0 ≤ wetVolume K (1/((n:ℝ)+1)) := measureReal_nonneg
  have hgap : (a/4)/((n:ℝ)+1) ≤ (a/n-(a/2)/n)/2 := by
    refine le_trans (div_le_div_of_nonneg_left (by positivity) hn'
      (by linarith : (n:ℝ) ≤ (n:ℝ)+1)) ?_
    exact le_of_eq (by ring)
  refine le_trans ?_ hv
  calc
    _ = ((n:ℝ)+1) * (wetVolume K (1/((n:ℝ)+1)) * b * ((a/4)/((n:ℝ)+1))^2) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul hmono hbB hb.le measureReal_nonneg)
        (pow_le_pow_left₀ (by positivity) hgap _) (sq_nonneg _)
        (mul_nonneg measureReal_nonneg (hb.le.trans hbB))) (by positivity)

end KiwiLean.R191
