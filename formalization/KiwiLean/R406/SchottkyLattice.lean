import KiwiLean.R406.FactorLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The preimages of integers by hyperbolic cosine are relatively dense in the plane. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky

private theorem cosh_step {x : ℝ} (p : 0 ≤ x) :
    ∃ t : ℝ, |x-t| ≤ 4 ∧ ∃ n : ℤ, Real.cosh t = n := by
  let k := ⌈Real.cosh x⌉
  have large : (k : ℝ) ≤ Real.cosh (x+4) := by
    have e : 2 ≤ Real.cosh 4 := by
      rw [Real.cosh_eq]
      linarith [Real.add_one_le_exp 4,Real.exp_pos (-4)]
    have b : 0 ≤ Real.sinh x * Real.sinh 4 :=
      mul_nonneg (Real.sinh_nonneg_iff.mpr p) (Real.sinh_nonneg_iff.mpr (by norm_num))
    rw [Real.cosh_add]
    have a : (k : ℝ) < Real.cosh x + 1 := Int.ceil_lt_add_one _
    nlinarith [Real.one_le_cosh x]
  obtain ⟨t,⟨lo,hi⟩,eq⟩ := intermediate_value_Icc (show x ≤ x + 4 by linarith)
    Real.continuous_cosh.continuousOn ⟨Int.le_ceil _,large⟩
  exact ⟨t,abs_le.mpr ⟨by linarith,by linarith⟩,k,eq⟩

private theorem cosh_net (x : ℝ) :
    ∃ t : ℝ, |x-t| ≤ 4 ∧ ∃ n : ℤ, Real.cosh t = n := by
  rcases le_total 0 x with h|h
  · exact cosh_step h
  obtain ⟨t,b,k,eq⟩ := cosh_step (neg_nonneg.mpr h)
  refine ⟨-t,?_,k,by rw [Real.cosh_neg,eq]⟩
  rwa [← abs_neg,show -(x - -t) = -x-t by ring]

theorem cosh_lattice (y : ℂ) :
    ∃ b : ℂ, ‖y-b‖ ≤ 4 + 2*Real.pi ∧ ∃ n : ℤ, cosh b = n := by
  obtain ⟨t,dist,k,eq⟩ := cosh_net y.re
  let m := ⌊y.im / (2*Real.pi)⌋
  have p := Real.two_pi_pos
  have lo : m * (2*Real.pi) ≤ y.im := (le_div_iff₀ p).mp (Int.floor_le _)
  have hi : y.im < ((m:ℝ) + 1)*(2*Real.pi) :=
    (div_lt_iff₀ p).mp (Int.lt_floor_add_one _)
  let b := (t:ℂ) + m * (2*Real.pi*I)
  refine ⟨b,?_,k,?_⟩
  · refine (norm_le_abs_re_add_abs_im _).trans ?_
    have h : |y.im - m * (2*Real.pi)| ≤ 2*Real.pi := abs_le.mpr ⟨by linarith,by linarith⟩
    simpa [b] using add_le_add dist h
  · unfold b
    rw [cosh_periodic.int_mul m,←ofReal_cosh,eq,ofReal_intCast]

end Schottky
end KiwiLean.R406
