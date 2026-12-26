import KiwiLean.S0003.RealNewton

/-! The infimum over finite-energy probability measures is the
reciprocal capacity, with the physical normalization κ restored. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Newton
open Set Filter Real MeasureTheory Arrangement
open scoped ENNReal

variable {d : ℕ} {S : Set (Space d)} {κ b : ℝ}

structure Trial (S : Set (Space d)) where
  μ : Measure (Space d)
  prob : IsProbabilityMeasure μ
  inside : ∀ᵐ w ∂μ, w ∈ S
  finite : energy μ ≠ ∞

instance (w : Trial S) : IsProbabilityMeasure w.μ := w.prob

lemma trial_inf (bp : 0 < b) (kp : 0 < κ) (cap : capacity S = ENNReal.ofReal b) :
    IsGLB (range (fun w : Trial S => (energy w.μ).toReal / κ)) (1 / (κ*b)) := by
  constructor
  · rintro _ ⟨w,rfl⟩
    have H : 1 / energy w.μ ≤ ENNReal.ofReal b := by
      rw [← cap]
      exact le_iSup_of_le w.μ (le_iSup_of_le w.prob (le_iSup_of_le w.inside le_rfl))
    rw [one_div,ENNReal.inv_le_iff_inv_le,← ENNReal.ofReal_inv_of_pos bp] at H
    have L := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top w.finite).mpr H
    rw [ENNReal.toReal_ofReal (by positivity)] at L
    change 1 / (κ*b) ≤ (energy w.μ).toReal / κ
    rw [one_div,mul_inv,div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right L (by positivity)
  intro y hy
  by_cases yp : 0 < y
  · have U : ENNReal.ofReal b ≤ ENNReal.ofReal ((κ*y)⁻¹) := by
      rw [← cap,capacity]
      refine iSup_le fun μ => iSup_le fun prob => iSup_le fun e => ?_
      rw [one_div,ENNReal.inv_le_iff_inv_le,ENNReal.ofReal_inv_of_pos (by positivity),inv_inv]
      by_cases h : energy μ = ∞
      · rw [h];exact le_top
      have L : y ≤ (energy μ).toReal / κ := hy ⟨⟨μ,prob,e,h⟩,rfl⟩
      rw [le_div_iff₀ kp,mul_comm] at L
      exact (ENNReal.ofReal_le_ofReal L).trans (ENNReal.ofReal_toReal h).le
    have H := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp U
    rw [← one_div,le_div_iff₀ (by positivity)] at H
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact le_trans (le_of_not_gt yp) (by positivity)

variable {ι : Type*} (sets : ι → Set (Space d))

def trials (i : ι) (w : Trial (sets i)) := w.μ

instance (i : ι) (w : Trial (sets i)) : IsProbabilityMeasure (trials sets i w) := w.prob

theorem trial_minimum (hd : 3 ≤ d) (i : ι) (bp : 0 < b) (kp : 0 < κ)
    (cap : capacity (sets i) = ENNReal.ofReal b) :
    IsGLB (range (Green.energy (trials sets) (Green.newton (d-2) κ) i)) (1 / (κ*b)) := by
  have E : Green.energy (trials sets) (Green.newton (d-2) κ) i =
      fun w => (energy w.μ).toReal / κ := by
    funext w
    exact (local_price hd w.finite i κ).2
  rw [E]
  exact trial_inf bp kp cap

#print axioms trial_minimum
end KiwiLean.S0003.Newton
