import KiwiLean.R033.JumpTail

/-! The second differences of the grid sign matrix use averaged masses of two adjacent intervals. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

def jumpCell (h : ℝ) (i : ℤ) := ∫ x in (i:ℝ)*h..((i:ℝ)+1)*h, sechDensity x

def jumpWeight (h : ℝ) (n : ℕ) :=
  if n = 0 then (1 - sechAlpha h 1)/2 else (sechAlpha h (n-1) - sechAlpha h (n+1))/4

theorem jumpCell_reflect (h : ℝ) (i : ℤ) : jumpCell h (-i-1) = jumpCell h i := by
  rw [jumpCell,jumpCell,jump_mass,jump_mass]
  push_cast
  rw [show (-(i:ℝ)-1+1)*h = -(i*h) by ring,show (-(i:ℝ)-1)*h = -((i+1)*h) by ring,
    jumpTail_neg,jumpTail_neg]
  ring

theorem jumpCell_nat {h : ℝ} (hp : 0 ≤ h) (n : ℕ) :
    jumpCell h n = (sechAlpha h n - sechAlpha h (n+1))/2 := by
  rw [jumpCell,jump_mass,Int.cast_natCast,← Nat.cast_one (R:=ℝ),← Nat.cast_add,
    jumpTail_alpha hp,jumpTail_alpha hp]

theorem jumpWeight_nat {h : ℝ} (hp : 0 ≤ h) (n : ℕ) :
    jumpWeight h n = (jumpCell h (n-1) + jumpCell h n)/2 := by
  cases n with
  | zero =>
    have e : sechAlpha h 0 = 1 := by
      rw [← jumpTail_alpha hp]
      simp [jumpTail]
    rw [jumpWeight,ite_eq_left rfl,Nat.cast_zero]
    rw [show (0:ℤ)-1 = -0-1 by ring,jumpCell_reflect]
    rw [show jumpCell h 0 = _ from jumpCell_nat hp 0,e]
    ring
  | succ n =>
    rw [jumpWeight,ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one,
      jumpCell_nat hp n.succ,Nat.cast_succ,add_sub_cancel_right,jumpCell_nat hp]
    ring

theorem jumpWeight_int {h : ℝ} (hp : 0 ≤ h) (i : ℤ) :
    jumpWeight h i.natAbs = (jumpCell h (i-1) + jumpCell h i)/2 := by
  rw [jumpWeight_nat hp,Int.natCast_natAbs]
  rcases le_total 0 i with p|p
  · rw [abs_of_nonneg p]
  rw [abs_of_nonpos p,jumpCell_reflect,show -i = -(i-1)-1 by ring,jumpCell_reflect,add_comm]

theorem jumpCell_pos {h : ℝ} (hp : 0 < h) (i : ℤ) : 0 < jumpCell h i := by
  exact intervalIntegral.integral_pos (by linarith : (i:ℝ)*h < (i+1)*h)
    sechDensity_cont.continuousOn (fun x _ => (sechDensity_pos x).le)
    ⟨_,left_mem_Icc.mpr (by linarith),sechDensity_pos _⟩

theorem jumpWeight_pos {h : ℝ} (hp : 0 < h) (n : ℕ) : 0 < jumpWeight h n := by
  rw [jumpWeight_nat hp.le]
  exact half_pos (add_pos (jumpCell_pos hp _) (jumpCell_pos hp _))

#print axioms jumpWeight_int
end KiwiLean.R033
