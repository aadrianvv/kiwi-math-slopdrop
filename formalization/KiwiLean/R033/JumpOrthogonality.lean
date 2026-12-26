import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import KiwiLean.R033.JumpSymbol

/-! Extract the zero Fourier coefficient on the principal half-period. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem jump_orthogonality {h : ℝ} (hp : 0 < h) (i : ℤ) :
    (∫ x in Ioc (0:ℝ) (π/h), cos ((i:ℝ)*h*x)) = if i = 0 then π/h else 0 := by
  rw [←intervalIntegral.integral_of_le (by positivity : 0 ≤ π/h)]
  by_cases e : i = 0
  · simp [e]
  have z : (i:ℝ)*h ≠ 0 := mul_ne_zero (by exact_mod_cast e) hp.ne'
  rw [ite_eq_right e,intervalIntegral.integral_comp_mul_left _ z,integral_cos,mul_zero,
    show (i:ℝ)*h*(π/h) = (i:ℝ)*π by field_simp,sin_int_mul_pi,sin_zero,sub_zero,smul_zero]

theorem jumpSymbol_integral {h : ℝ} (hp : 0 < h) :
    let S := Ioc (0:ℝ) (π/h)
    IntegrableOn (jumpSymbol h) S ∧ (∫ x in S, jumpSymbol h x) = jumpWeight h 0 * (π/h) := by
  intro S
  let f := fun (i : ℤ) (x : ℝ) => jumpWeight h i.natAbs * cos ((i:ℝ)*h*x)
  have int (i : ℤ) : IntegrableOn (f i) S :=
    (show Continuous (f i) by unfold f; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have sm : Summable (fun i : ℤ => ∫ x in S, ‖f i x‖) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _)) ?_
      ((jumpWeight_sum hp).summable.mul_left (volume.real S))
    intro i
    rw [←smul_eq_mul,←setIntegral_const]
    refine setIntegral_mono (int i).norm (integrableOn_const measure_Ioc_lt_top.ne) ?_
    intro x
    dsimp only [f]
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (jumpWeight_pos hp _)]
    exact mul_le_of_le_one_right (jumpWeight_pos hp _).le (abs_cos_le_one _)
  have eq : (∫ x in S, jumpSymbol h x) = jumpWeight h 0 * (π/h) := by
    unfold jumpSymbol
    rw [←integral_tsum_of_summable_integral_norm int sm,tsum_eq_single (0:ℤ)]
    · unfold f S
      rw [integral_const_mul,jump_orthogonality hp]
      simp
    intro i hi
    unfold f S
    rw [integral_const_mul,jump_orthogonality hp,ite_eq_right hi,mul_zero]
  refine ⟨?_,eq⟩
  by_contra fail
  rw [integral_undef fail] at eq
  exact (mul_pos (jumpWeight_pos hp 0) (by positivity : 0 < π/h)).ne eq

#print axioms jumpSymbol_integral
end KiwiLean.R033
