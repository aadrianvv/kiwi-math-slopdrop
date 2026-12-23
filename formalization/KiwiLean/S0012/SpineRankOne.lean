import KiwiLean.S0012.SpineLinear
import KiwiLean.S0012.SpineL2Real
import Mathlib.Tactic.Linarith

/-! A rank-one subtraction bound for the literal depth averages, avoiding
a quotient-space construction. The normalized cutoff h will have mean 1. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

theorem spine_real_rankone_norm (Q : Measure Tree) (w g h : Tree→ℝ) (n : ℕ)
    (c F H C ε : ℝ) (hH : 0≤H) (hε : 0≤ε) (hg : MemLp g 2 Q) (_hh : MemLp h 2 Q)
    (hPg : MemLp (spineAverageReal w (g-c • h) n) 2 Q)
    (hgB : lpNorm g 2 Q≤F) (hhB : lpNorm h 2 Q≤H)
    (hc : |c|≤C*F)
    (hContr : lpNorm (spineAverageReal w h n) 2 Q≤lpNorm h 2 Q)
    (hCenter : lpNorm (spineAverageReal w (g-c • h) n) 2 Q≤ε*lpNorm (g-c • h) 2 Q) :
    lpNorm (spineAverageReal w g n) 2 Q ≤(C*H+ε*(1+C*H))*F := by
  have hn : lpNorm (g-c • h) 2 Q≤(1+C*H)*F := calc
    _ ≤ lpNorm g 2 Q+lpNorm (c • h) 2 Q := lpNorm_sub_le hg (by norm_num)
    _ ≤ F+|c| *H := by rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs]; gcongr
    _ ≤ F+(C*F)*H := by gcongr
    _ = _ := by ring
  have e : spineAverageReal w g n=spineAverageReal w (g-c • h) n+c • spineAverageReal w h n := by
    rw [spine_real_sub,spine_real_smul,sub_add_cancel]
  calc
    _ ≤ lpNorm (spineAverageReal w (g-c • h) n) 2 Q+lpNorm (c • spineAverageReal w h n) 2 Q := by
      rw [e]
      exact lpNorm_add_le hPg (by norm_num)
    _ ≤ ε*lpNorm (g-c • h) 2 Q+|c| *H := by
      rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs]
      exact add_le_add hCenter (mul_le_mul_of_nonneg_left (hContr.trans hhB) (abs_nonneg _))
    _ ≤ ε*((1+C*H)*F)+(C*F)*H := by gcongr
    _ = _ := by ring

#print axioms spine_real_rankone_norm
end
end KiwiLean.S0012
