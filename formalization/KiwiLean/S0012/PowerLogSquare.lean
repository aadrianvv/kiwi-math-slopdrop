import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Any finite 1+η offspring moment implies the log-square moment used
for the heavy-tail-compatible L¹ population convergence argument. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory
open scoped ENNReal NNReal
noncomputable section

theorem offspring_log_square_pointwise (η : ℝ) (hη : 0<η) (k : ℕ) :
    (k:ℝ)*(Real.log (1+(k:ℝ)))^2 ≤
      ((2:ℝ)^η/(η/2)^2)*(k:ℝ)^(1+η) := by
  by_cases hk : k=0
  · subst k; simp; positivity
  have kpos : 0<(k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have k1 : (1:ℝ)≤k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hlog : 0≤Real.log (1+(k:ℝ)) := Real.log_nonneg (by have hk' : (0:ℝ)≤k := Nat.cast_nonneg _; linarith)
  have h := Real.log_le_rpow_div (x:=1+(k:ℝ)) (by positivity) (show 0<η/2 by positivity)
  have h2 := pow_le_pow_left₀ hlog h 2
  have H : (1+(k:ℝ))^(η/2) ≤ (2*(k:ℝ))^(η/2) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have H2 : ((1+(k:ℝ))^(η/2))^2≤((2*(k:ℝ))^(η/2))^2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) H _
  have E : ((2*(k:ℝ))^(η/2))^2=2^η*(k:ℝ)^η := by
    rw [←Real.rpow_mul_natCast (by positivity) (η/2) 2]
    rw [show η/2*((2:ℕ):ℝ)=η by norm_num]
    exact Real.mul_rpow (by norm_num) kpos.le
  calc
    _ ≤ (k:ℝ)*(((1+(k:ℝ))^(η/2))/(η/2))^2 := mul_le_mul_of_nonneg_left h2 kpos.le
    _ = (k:ℝ)*(((1+(k:ℝ))^(η/2))^2/(η/2)^2) := by rw [div_pow]
    _ ≤ (k:ℝ)*((2^η*(k:ℝ)^η)/(η/2)^2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (H2.trans_eq E) (sq_nonneg _)) kpos.le
    _ = _ := by
      rw [Real.rpow_add kpos,Real.rpow_one]
      ring

theorem power_implies_log_square (ν : Measure ℕ) (η : ℝ) (hη : 0<η)
    (hK : (∫⁻ k,ENNReal.ofReal ((k:ℝ)^(1+η)) ∂ν)≠∞) :
    Integrable (fun k : ℕ=>(k:ℝ)*(Real.log (1+(k:ℝ)))^2) ν := by
  have hP : Integrable (fun k : ℕ=>(k:ℝ)^(1+η)) ν :=
    ⟨Measurable.of_discrete.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun k=>Real.rpow_nonneg (Nat.cast_nonneg k) _)).mpr (lt_top_iff_ne_top.mpr hK)⟩
  let C := (2:ℝ)^η/(η/2)^2
  refine (hP.const_mul C).mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun k=>?_ )
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _))]
  exact offspring_log_square_pointwise η hη k

#print axioms offspring_log_square_pointwise
#print axioms power_implies_log_square
end
end KiwiLean.S0012
