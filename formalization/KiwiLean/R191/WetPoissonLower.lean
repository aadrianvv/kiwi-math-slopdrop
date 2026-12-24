import KiwiLean.R191.PoissonLower
import KiwiLean.R191.PoissonUpper

/-!
# R191: wet-volume lower estimates transfer to Poisson sampling

In the central count range, the two wet scales differ by at most a factor
two in either direction. Thus each of the classical binomial lower bounds
implies its exact Poisson counterpart. The only variance hypotheses concern
the fixed-size model.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace KiwiLean.R191

variable {d n i N : ℕ} {K : Set (Ambient d)} {c : ℝ} {r : ℝ≥0}

/-- Conversion constant, positive whenever the binomial coefficient is. -/
noncomputable def lowerPoissonFactor (d : ℕ) (c : ℝ) :=
  c / (4 * (wetFactor d * 2^d))

theorem lowerPoissonFactor_pos (d : ℕ) (hc : 0 < c) : 0 < lowerPoissonFactor d c := by
  have := wetFactor_pos d
  unfold lowerPoissonFactor
  positivity

private theorem central_wet (hd : 2 ≤ d) (hK : IsCompact K) (hc : Convex ℝ K)
    (hvol : volume K = 1) (hr : 8 ≤ (r:ℝ))
    (h₁ : (r:ℝ)/2 ≤ n) (h₂ : (n:ℝ) ≤ 2*r) :
    wetVolume K (1/r) ≤ wetFactor d * 2^d * wetVolume K (1/n) := by
  have hr₀ : 0 < (r:ℝ) := by linarith
  have hn : 1 ≤ (n:ℝ) := by linarith
  have hm : 1/(r:ℝ) ≤ 2/(n:ℝ) := by
    rw [div_le_div_iff₀ hr₀ (by linarith)]
    linarith
  exact (wetVolume_mono hvol hm).trans
    (wetComparison_auto hd hK hc hvol hn 2 (by norm_num))

private theorem compare_scale {s t : ℝ} (hd : 2 ≤ d) (hK : IsCompact K)
    (hc : Convex ℝ K) (hvol : volume K = 1) (hr : 8 ≤ (r:ℝ)) (h : 0 ≤ c)
    (h₁ : (r:ℝ)/2 ≤ n) (h₂ : (n:ℝ) ≤ 2*r) (hs : 0 ≤ s) (hst : s ≤ 2*t) :
    2 * (lowerPoissonFactor d c * s * wetVolume K (1/r)) ≤ c * t * wetVolume K (1/n) := by
  have hp := wetFactor_pos d
  have hw : 0 ≤ wetVolume K (1/r) := measureReal_nonneg
  have ht : 0 ≤ t := by linarith
  have hl : 0 ≤ lowerPoissonFactor d c := by unfold lowerPoissonFactor; positivity
  calc
    _ ≤ 2 * (lowerPoissonFactor d c * (2*t) * (wetFactor d * 2^d * wetVolume K (1/n))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hst hl)
        (central_wet hd hK hc hvol hr h₁ h₂) hw (by positivity)) (by norm_num)
    _ = _ := by unfold lowerPoissonFactor; field_simp; ring

theorem poisson_volume_lower_of_binomial (hd : 2 ≤ d) (hK : IsCompact K)
    (hc : Convex ℝ K) (hvol : volume K = 1) (hr : 8 ≤ (r:ℝ))
    (hN : 2*(N:ℝ) ≤ r) (h : 0 < c)
    (hbin : ∀ n : ℕ, N ≤ n → c * (1/n) * wetVolume K (1/n) ≤
      variance (sample (hullVolume volume) n) (iid (volume.restrict K) n)) :
    lowerPoissonFactor d c * (1/(r:ℝ)) * wetVolume K (1/r) ≤
      variance id (poissonLaw (volume.restrict K) (hullVolume volume) r) := by
  let : IsProbabilityMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ,hvol]⟩
  have hp := lowerPoissonFactor_pos d h
  have hw : 0 ≤ wetVolume K (1/r) := measureReal_nonneg
  have hr₀ : 0 < (r:ℝ) := by linarith
  rw [poissonLaw_congr _ (hullVolume_eq_clipped_ae hK hc hvol) r]
  refine le_trans (le_of_eq (show _ = 2 * (lowerPoissonFactor d c * (1/(r:ℝ)) *
    wetVolume K (1/r)) / 2 by ring))
    (poisson_variance_lower _ hr
      (regular_clippedHullVolume volume hK.measurableSet (by simp [hvol]))
      (clippedHullVolume_bound hvol) (by positivity) ?_)
  intro n hn hn'
  have hn₀ : 0 < (n:ℝ) := by linarith
  rw [← variance_congr (hullVolume_eq_clipped_ae hK hc hvol n)]
  refine le_trans (compare_scale hd hK hc hvol hr h.le hn hn' (by positivity) ?_)
    (hbin n (by exact_mod_cast (show (N:ℝ) ≤ n by linarith)))
  rw [← mul_div_assoc,div_le_div_iff₀ hr₀ hn₀]
  linarith

theorem poisson_face_lower_of_binomial (hd : 2 ≤ d) (hK : IsCompact K)
    (hc : Convex ℝ K) (hvol : volume K = 1) (hr : 8 ≤ (r:ℝ))
    (hN : 2*(N:ℝ) ≤ r) (h : 0 < c)
    (hbin : ∀ n : ℕ, N ≤ n → c * n * wetVolume K (1/n) ≤
      variance (sample (hullFaceCount i) n) (iid (volume.restrict K) n)) :
    lowerPoissonFactor d c * (r:ℝ) * wetVolume K (1/r) ≤
      variance id (poissonLaw (volume.restrict K) (hullFaceCount i) r) := by
  let : IsProbabilityMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ,hvol]⟩
  have hp := lowerPoissonFactor_pos d h
  have hw : 0 ≤ wetVolume K (1/r) := measureReal_nonneg
  refine le_trans (le_of_eq (show _ = 2 * (lowerPoissonFactor d c * (r:ℝ) *
    wetVolume K (1/r)) / 2 by ring))
    (poisson_variance_lower _ hr (regular_hullFaceCount i)
      (fun _ y => hullFaceCount_le_two_pow i y) (by positivity) ?_)
  intro n hn hn'
  exact (compare_scale hd hK hc hvol hr h.le hn hn' (NNReal.coe_nonneg r)
    (by linarith : (r:ℝ) ≤ 2*n)).trans
    (hbin n (by exact_mod_cast (show (N:ℝ) ≤ n by linarith)))

end KiwiLean.R191
