import KiwiLean.R033.JumpMode
import KiwiLean.R033.JumpOrthogonality
import KiwiLean.R033.JumpSymbolBudget

/-! Fourier coefficients of powers of the discrete symbol satisfy the walk recursion. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

def jumpCoeff (h : ℝ) (m : ℕ) (i : ℤ) :=
  h/π * ∫ s in Ioc (0:ℝ) (π/h), jumpSymbol h s ^ m * jumpMode h i s

theorem jumpCoeff_zero {h : ℝ} (hp : 0 < h) (i : ℤ) :
    jumpCoeff h 0 i = if i = 0 then 1 else 0 := by
  simp only [jumpCoeff,pow_zero,one_mul,jumpMode,jump_orthogonality hp]
  split
  · field_simp
  · rw [mul_zero]

theorem jumpCoeff_step {h : ℝ} (hp : 0 < h) (m : ℕ) (i : ℤ) :
    HasSum (fun j : ℤ => jumpWeight h j.natAbs * jumpCoeff h m (i+j))
      (jumpCoeff h (m+1) i) := by
  let S := Ioc (0:ℝ) (π/h)
  let f := fun (j : ℤ) (x : ℝ) =>
    jumpWeight h j.natAbs * (jumpSymbol h x ^ m * jumpMode h (i+j) x)
  have int (j : ℤ) : IntegrableOn (f j) S := by
    have H := jumpSymbol_cont hp
    exact (show Continuous (f j) by unfold f jumpMode; fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have sm : Summable (fun j : ℤ => ∫ x in S, ‖f j x‖) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg (fun _ => norm_nonneg _)) ?_
      ((jumpWeight_sum hp).summable.mul_left (volume.real S))
    intro j
    rw [←smul_eq_mul,←setIntegral_const]
    refine setIntegral_mono (int j).norm (integrableOn_const measure_Ioc_lt_top.ne) ?_
    intro x
    dsimp only [f]
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (jumpWeight_pos hp _),abs_mul,abs_pow]
    exact mul_le_of_le_one_right (jumpWeight_pos hp _).le
      ((mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
        (pow_le_one₀ (abs_nonneg _) (jumpSymbol_abs hp _)))
  have eq (s : ℝ) : ∑' j, f j s = jumpSymbol h s ^ (m+1) * jumpMode h i s := by
    refine HasSum.tsum_eq ?_
    rw [pow_succ,mul_assoc]
    refine ((jumpMode_shift hp s i).mul_left (jumpSymbol h s ^ m)).congr_fun ?_
    intro j
    unfold f
    ring
  have H := hasSum_integral_of_summable_integral_norm int sm
  simp_rw [eq] at H
  refine (H.mul_left (h/π)).congr_fun ?_
  intro j
  unfold f jumpCoeff S
  rw [integral_const_mul]
  ring

#print axioms jumpCoeff_step
end KiwiLean.R033
