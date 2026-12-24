import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! The exact finite (not just asymptotic) Kac Gram matrix on the
hyperbolic chart. The time change is x=tanh(t/2), the deterministic
positive normalization sech(t/2). No independence or limiting-process
approximation is used by this algebraic identity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset Filter Real
open scoped Topology

def arg (t : ℝ) : ℝ := Real.tanh (t/2)
def amplitude (t : ℝ) : ℝ := (Real.cosh (t/2))⁻¹
def weight (t : ℝ) (i : ℕ) : ℝ := amplitude t * arg t ^ i
def stationary (s t : ℝ) : ℝ := (Real.cosh ((s-t)/2))⁻¹

theorem amplitude_pos (t : ℝ) : 0 < amplitude t := inv_pos.mpr (Real.cosh_pos _)
theorem abs_arg (t : ℝ) : |arg t| < 1 := Real.abs_tanh_lt_one _
theorem abs_arg_mul (s t : ℝ) : |arg s * arg t| < 1 := by
  rw [abs_mul]
  simpa only [one_mul] using mul_lt_mul_of_nonneg (abs_arg s) (abs_arg t) (abs_nonneg _) (abs_nonneg _)

theorem scale_gap (s t : ℝ) :
    amplitude s * amplitude t * Real.cosh ((s-t)/2) = 1 - arg s * arg t := by
  rw [show (s-t)/2=s/2-t/2 by ring,Real.cosh_sub]
  simp only [amplitude,arg,Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos (s/2)).ne',(Real.cosh_pos (t/2)).ne']

theorem finite_gram (d : ℕ) (s t : ℝ) :
    ∑ i ∈ range d, weight s i * weight t i =
      stationary s t * (1-(arg s*arg t)^d) := by
  have er : ∀ i:ℕ, weight s i * weight t i =
      (amplitude s * amplitude t)*(arg s*arg t)^i := by
    intro i; unfold weight; rw [mul_pow]; ring
  simp_rw [er]
  rw [← Finset.mul_sum]
  have lt1 : arg s * arg t ≤ 1 := (le_abs_self _).trans (abs_arg_mul s t).le
  have eq := geom_sum_mul_of_le_one lt1 d
  apply (mul_left_cancel₀ (Real.cosh_pos ((s-t)/2)).ne')
  calc
    Real.cosh ((s-t)/2) * ((amplitude s*amplitude t)*∑ i∈range d, (arg s*arg t)^i)
        = (∑ i∈range d, (arg s*arg t)^i) * (amplitude s*amplitude t * Real.cosh ((s-t)/2)) := by ring
    _ = 1 - (arg s * arg t) ^ d := by rw [scale_gap,eq]
    _ = Real.cosh ((s-t)/2) * (stationary s t * (1-(arg s*arg t)^d)) := by
      unfold stationary; field_simp

theorem finite_gram_limit (s t : ℝ) :
    Tendsto (fun d:ℕ => ∑ i∈range d, weight s i * weight t i) atTop (𝓝 (stationary s t)) := by
  simp_rw [finite_gram]
  have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_arg_mul s t)
  simpa using (tendsto_const_nhds (x:=stationary s t)).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub h)

#print axioms finite_gram
#print axioms finite_gram_limit
end KiwiLean.R033
