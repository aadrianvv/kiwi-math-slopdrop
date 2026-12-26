import KiwiLean.R033.JumpWeight

/-! Monotonicity of the jump weights and a sharp mesh bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem sechDensity_mono {x y : ℝ} (xp : 0 ≤ x) (le : x ≤ y) :
    sechDensity y ≤ sechDensity x := by
  unfold sechDensity
  apply inv_anti₀ (mul_pos (by positivity) (cosh_pos _))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [cosh_le_cosh,abs_of_nonneg (by positivity : 0 ≤ x/2),
    abs_of_nonneg (by linarith : 0 ≤ y/2)]
  linarith

theorem jumpCell_mono {h : ℝ} (hp : 0 < h) (n : ℕ) :
    jumpCell h (n+1) ≤ jumpCell h n := by
  let a := (n:ℝ)*h
  let b := ((n:ℝ)+1)*h
  have ha : 0 ≤ a := by unfold a; positivity
  have ab : a ≤ b := by unfold a b; linarith
  have inc : (∫ x in a..b, sechDensity (x+h)) ≤ ∫ x in a..b, sechDensity x := by
    refine intervalIntegral.integral_mono_on ab
      ((sechDensity_cont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
      (sechDensity_cont.intervalIntegrable _ _) ?_
    intro x hx
    exact sechDensity_mono (ha.trans hx.1) (le_add_of_nonneg_right hp.le)
  rw [intervalIntegral.integral_comp_add_right] at inc
  unfold jumpCell
  push_cast
  rwa [show a+h = b by unfold a b; ring,
    show b+h = ((n:ℝ)+1+1)*h by unfold b; ring] at inc

theorem jumpWeight_mono {h : ℝ} (hp : 0 < h) : Antitone (jumpWeight h) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [jumpWeight_nat hp.le,jumpWeight_nat hp.le,Nat.cast_succ,add_sub_cancel_right]
  have next := jumpCell_mono hp n
  have prev : jumpCell h n ≤ jumpCell h (n-1) := by
    cases n with
    | zero =>
      rw [Nat.cast_zero,show (0:ℤ)-1 = -0-1 by ring,jumpCell_reflect]
    | succ k =>
      rw [Nat.cast_succ,add_sub_cancel_right]
      exact jumpCell_mono hp k
  linarith

theorem jumpWeight_max {h : ℝ} (hp : 0 < h) (n : ℕ) :
    jumpWeight h n ≤ h/(2*π) := by
  refine (jumpWeight_mono hp (Nat.zero_le n)).trans ?_
  rw [jumpWeight_nat hp.le,Nat.cast_zero,show (0:ℤ)-1 = -0-1 by ring,jumpCell_reflect,
    add_self_div_two,jumpCell,Int.cast_zero,zero_mul,zero_add,one_mul]
  have hi := intervalIntegral.integral_mono_on (μ:=volume) hp.le (sechDensity_cont.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)
    (fun x hx => sechDensity_mono (x:=0) (y:=x) le_rfl hx.1)
  refine hi.trans_eq ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,sechDensity,
    zero_div,cosh_zero,mul_one,div_eq_mul_inv]

#print axioms jumpWeight_mono
#print axioms jumpWeight_max
end KiwiLean.R033
