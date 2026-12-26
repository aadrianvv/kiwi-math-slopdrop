import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The integral of the positive logarithmic kernel used to compute the sech trace constant. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set MeasureTheory Real Filter
open scoped Topology

def logGeometric (a x : ℝ) := -log (1 - exp (-a*x))

theorem logGeometric_integral {a : ℝ} (ap : 0 < a) :
    (∫ x in Ioi (0 : ℝ), logGeometric a x) = π^2 / (6*a) := by
  let f := fun (n : ℕ) (x : ℝ) => exp ((-a*(n+1))*x) / (n+1)
  have series : HasSum (fun n : ℕ => 1 / ((n:ℝ)+1)^2) (π^2 / 6) := by
    suffices HasSum (fun n : ℕ => 1 / ((↑(n+1) : ℝ))^2) (π^2 / 6) by simpa using this
    rw [hasSum_nat_add_iff (f:=fun n : ℕ => 1 / (n:ℝ)^2) 1]
    simpa using hasSum_zeta_two
  have int (n : ℕ) : IntegrableOn (f n) (Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi (show -a*((n:ℝ)+1) < 0 by
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ap) (by positivity)) 0).div_const _
  have val (n : ℕ) : (∫ x in Ioi (0:ℝ), f n x) = (1 / ((n:ℝ)+1)^2) / a := by
    unfold f
    rw [integral_div,integral_exp_mul_Ioi (mul_neg_of_neg_of_pos
      (neg_lt_zero.mpr ap) (by positivity)),mul_zero,exp_zero]
    field_simp
  have sums : HasSum (fun n : ℕ => ∫ x in Ioi (0:ℝ), f n x) (π^2/(6*a)) := by
    simp_rw [val]
    rw [←div_div]
    exact series.div_const _
  have bound : Summable (fun n : ℕ => ∫ x in Ioi (0:ℝ), ‖f n x‖) := by
    refine sums.summable.congr fun n => integral_congr_ae (ae_of_all _ fun x => ?_)
    exact (Real.norm_of_nonneg (by unfold f; positivity : 0 ≤ f n x)).symm
  rw [←sums.tsum_eq,integral_tsum_of_summable_integral_norm int bound]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have xp : 0 < x := hx
  have small : |exp (-a*x)| < 1 := by
    rw [abs_of_pos (exp_pos _),exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ap) xp
  refine ((Real.hasSum_pow_div_log_of_abs_lt_one small).congr_fun ?_).tsum_eq.symm
  intro n
  unfold f
  rw [←exp_nat_mul,Nat.cast_add,Nat.cast_one]
  ring_nf

theorem logGeometric_integrable {a : ℝ} (ap : 0 < a) :
    IntegrableOn (logGeometric a) (Ioi (0:ℝ)) := by
  by_contra fail
  have h := logGeometric_integral ap
  rw [integral_undef fail] at h
  exact (by positivity : 0 < π^2/(6*a)).ne h

#print axioms logGeometric_integral
end KiwiLean.R033
