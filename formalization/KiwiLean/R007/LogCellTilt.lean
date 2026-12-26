import KiwiLean.R007.LogCellInterval
import KiwiLean.P4a.TiltHolder
import Mathlib.Analysis.PSeries

/-! # A single Cameron–Martin direction for every log interval

A weighted sum of unit translates yields a barrier decaying polynomially
in log time. Its Gaussian change-of-measure cost is independent of the
starting index and length of the persistence window.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real Gaussian KiwiLean.P4a.Isonormal
open scoped ENNReal NNReal Classical Topology RealInnerProductSpace MeasureTheory ProbabilityTheory

def direction : Driving := ∑' n : ℕ, (1/(n:ℝ)^2) • load n

theorem direction_summable :
    Summable (fun n : ℕ => (1/(n:ℝ)^2) • load n) := by
  refine Summable.of_norm_bounded
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))) ?_
  intro n
  have hn : ‖load n‖^2 = 1 := by
    rw [←real_inner_self_eq_norm_sq,load_inner]
    simp [Gaussian.covariance]
  have h1 : ‖load n‖ = 1 := by nlinarith [norm_nonneg (load n)]
  rw [norm_smul,h1,mul_one,Real.norm_of_nonneg (by positivity)]

def envelope (t : ℝ) := 1/(t+1)^2 * exp (-1)

theorem direction_bound {T t : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    envelope T ≤ ⟪load t,direction⟫ := by
  have hs := direction_summable.hasSum.mapL (innerSL ℝ (load t))
  simp only [innerSL_apply_apply,real_inner_smul_right,load_inner] at hs
  let k := ⌊t⌋₊+1
  have hk : t < (k:ℝ) := by simpa [k] using Nat.lt_floor_add_one t
  have hk' : (k:ℝ) ≤ t+1 := by simpa [k] using add_le_add_left (Nat.floor_le ht) 1
  have hp := ht.trans_lt hk
  have he := hs.summable.sum_le_tsum {k} (fun n _ => by unfold Gaussian.covariance; positivity)
  rw [Finset.sum_singleton,hs.tsum_eq] at he
  apply le_trans _ he
  unfold envelope Gaussian.covariance
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hp.le (by linarith) 2)
  · apply le_trans _ (le_mul_of_one_le_left (exp_pos _).le (by simp; positivity))
    rw [exp_le_exp,abs_of_nonneg (sub_nonneg.mpr hk.le)]
    linarith

theorem direction_ne : direction ≠ 0 := by
  intro h
  have h1 := direction_bound (le_refl (0:ℝ)) le_rfl
  rw [h,inner_zero_right] at h1
  exact (not_le_of_gt (show 0 < envelope 0 by unfold envelope; positivity)) h1

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem uniform_tilt (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r : ℝ} (hr : 1 < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ a T δ : ℝ, 0 ≤ a → 0 ≤ T → δ ≤ envelope (a+T) →
      P.real (softInterval J a T δ) ≤ B*(P.real (softInterval J a T 0))^(1-1/r) := by
  let _ : IsProbabilityMeasure P := (law 0).hasGaussianLaw.isProbabilityMeasure
  let v : Driving := ‖direction‖⁻¹ • (-direction)
  have hv : ‖v‖ = 1 := by
    simpa [v] using (norm_smul_inv_norm (𝕜:=ℝ) (neg_ne_zero.mpr direction_ne))
  obtain ⟨B,hB,h⟩ := tilt_tests law hv ‖direction‖ r hr
  refine ⟨B,hB,fun a T δ ha ht hd => le_trans ?_ (h (tests a T) (fun _ => 0))⟩
  refine measureReal_mono ?_
  intro ω hω i
  have hm := KiwiLean.P4a.grid_mem ht i
  apply sub_nonpos.mpr
  rw [show ‖direction‖ * ⟪tests a T i,v⟫ = ⟪load (a+KiwiLean.P4a.grid T i),direction⟫ by
    unfold tests v
    rw [real_inner_smul_right,inner_neg_left,inner_neg_right,neg_neg,
      ←mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr direction_ne),one_mul]]
  exact ((hω i).trans hd).trans
    (direction_bound (add_nonneg ha hm.1) (add_le_add le_rfl hm.2))

#print axioms uniform_tilt
end KiwiLean.R007.Switch.Low
