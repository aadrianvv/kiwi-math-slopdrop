import KiwiLean.R400.FixedSchifferFourierNeumann
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sharp enough planar Fourier ℓ¹ estimate from one mixed L² derivative

Use the separable weight (1+i n₁)(1+i n₂). Its reciprocal is
square-summable, so Cauchy--Schwarz bounds the absolute Fourier norm
by the weighted ℓ² norm. On the unit torus this corresponds to
(1+(2π)⁻¹∂₁)(1+(2π)⁻¹∂₂), needing only one derivative in each coordinate.
-/

namespace KiwiLean.R400.FixedSchifferFourierWeight

open Complex
open scoped lp NNReal ENNReal
open FixedSchifferFourierNeumann
noncomputable section

def axisWeight (k : ℤ) : ℂ := 1+I*(k:ℂ)

def productWeight (n : ℤ × ℤ) : ℂ := axisWeight n.1*axisWeight n.2

private theorem weight_axis_norm_sq (k : ℤ) : ‖axisWeight k‖^2=1+(k:ℝ)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [axisWeight,add_re,add_im,one_re,one_im,mul_re,mul_im,I_re,I_im,
    intCast_re,intCast_im,zero_mul,one_mul,sub_zero,zero_add,add_zero]
  ring

private theorem weight_axis_ne_zero (k : ℤ) : axisWeight k≠0 := by
  intro h
  have norm := weight_axis_norm_sq k
  rw [h,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] at norm
  nlinarith [sq_nonneg (k:ℝ)]

theorem productWeight_ne_zero (n : ℤ × ℤ) : productWeight n≠0 :=
  mul_ne_zero (weight_axis_ne_zero n.1) (weight_axis_ne_zero n.2)

def reciprocalAxisSq (k : ℤ) : ℝ := 1/(1+(k:ℝ)^2)

private theorem sum_reciprocal_axis : Summable reciprocalAxisSq := by
  let δ : ℤ→ℝ := fun k => if k=0 then 1 else 0
  have δsum : Summable δ := (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable
  have psum : Summable (fun k : ℤ => (1:ℝ)/(k:ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by decide : 1<(2:ℕ))
  apply Summable.of_nonneg_of_le (fun _ => by dsimp [reciprocalAxisSq]; positivity) _ (δsum.add psum)
  intro k
  change reciprocalAxisSq k≤(if k=0 then 1 else 0)+1/(k:ℝ)^2
  by_cases zero : k=0
  · simp [zero,reciprocalAxisSq]
  · have knz : (k:ℝ)≠0 := by exact_mod_cast zero
    rw [ite_eq_right zero,zero_add]
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_ne_zero knz) (by linarith)

private theorem inv_product_weight_sq (n : ℤ × ℤ) :
    ‖(productWeight n)⁻¹‖^2=reciprocalAxisSq n.1*reciprocalAxisSq n.2 := by
  rw [productWeight,norm_inv,norm_mul,inv_pow,mul_pow,
    weight_axis_norm_sq,weight_axis_norm_sq,mul_inv]
  simp only [reciprocalAxisSq,one_div]

def inverseWeights : ℓ²(ℤ × ℤ,ℂ) :=
  ⟨fun n => (productWeight n)⁻¹,by
    change Memℓp (fun n : ℤ × ℤ => (productWeight n)⁻¹) 2
    have sum := sum_reciprocal_axis.mul_of_nonneg sum_reciprocal_axis
      (fun k => by dsimp [reciprocalAxisSq]; positivity)
      (fun k => by dsimp [reciprocalAxisSq]; positivity)
    rw [memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)]
    rw [show (2:ℝ≥0∞).toReal=2 by norm_num]
    simp only [Real.rpow_two,inv_product_weight_sq]
    exact sum⟩

private theorem two_holder :
    (2:ℝ≥0∞).toReal.HolderConjugate (2:ℝ≥0∞).toReal := by
  rw [Real.holderConjugate_iff]
  norm_num

/-- Transfer the actual weighted squared-sum estimate to a controlled ℓ¹ sequence. -/
theorem exists_l1_of_weighted_l2 {a : ℤ × ℤ → ℂ} (b : ℓ²(ℤ × ℤ,ℂ))
    (relation : ∀ n, b n=productWeight n*a n) :
    ∃ A : Coefficients (ℤ × ℤ), (∀ n, A n=a n) ∧ ‖A‖≤‖inverseWeights‖*‖b‖ := by
  have corr (n : ℤ × ℤ) : inverseWeights n*b n=a n := by
    change (productWeight n)⁻¹*b n=a n
    rw [relation,← mul_assoc,inv_mul_cancel₀ (productWeight_ne_zero n),one_mul]
  obtain ⟨sm,norm⟩ := lp.tsum_mul_le_mul_norm two_holder inverseWeights b
  have eq (n : ℤ × ℤ) : ‖a n‖=‖inverseWeights n‖*‖b n‖ := by
    rw [← corr n,norm_mul]
  have sa : Summable (fun n => ‖a n‖) := sm.congr (fun n => (eq n).symm)
  let A : Coefficients (ℤ × ℤ) := ⟨a,by
    change Memℓp a 1
    simpa [Memℓp] using sa⟩
  refine ⟨A,fun _ => rfl,?_⟩
  rw [coefficient_norm]
  change (∑' n, ‖a n‖) ≤ _
  simpa only [eq] using norm

end
end KiwiLean.R400.FixedSchifferFourierWeight
