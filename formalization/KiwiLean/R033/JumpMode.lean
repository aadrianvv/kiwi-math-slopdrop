import KiwiLean.R033.JumpSymbolDecay

/-! Multiplication by the lattice symbol translates the cosine modes by the jump distribution. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

def jumpMode (h : ℝ) (i : ℤ) (x : ℝ) := cos ((i:ℝ)*h*x)

theorem jumpMode_shift {h : ℝ} (hp : 0 < h) (s : ℝ) (i : ℤ) :
    HasSum (fun j : ℤ => jumpWeight h j.natAbs * jumpMode h (i+j) s)
      (jumpSymbol h s * jumpMode h i s) := by
  let f := fun j : ℤ => jumpWeight h j.natAbs * jumpMode h (i+j) s
  have sm : Summable f := by
    refine Summable.of_norm_bounded (jumpWeight_sum hp).summable fun j => ?_
    unfold f
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (jumpWeight_pos hp _)]
    exact mul_le_of_le_one_right (jumpWeight_pos hp _).le (abs_cos_le_one _)
  have rev : HasSum (fun j : ℤ => f (-j)) (∑' j, f j) := (Equiv.neg ℤ).hasSum_iff.mpr sm.hasSum
  have add : HasSum (fun j => (f j + f (-j))/2) (∑' j, f j) := by
    simpa only [add_self_div_two] using (sm.hasSum.add rev).div_const 2
  have alt : HasSum (fun j => (f j + f (-j))/2) (jumpSymbol h s * jumpMode h i s) := by
    refine ((jumpSymbol_summable hp s).hasSum.mul_right (jumpMode h i s)).congr_fun ?_
    intro j
    simp only [f,jumpMode,Int.natAbs_neg,Int.cast_add,Int.cast_neg,←mul_add,cos_add_cos]
    rw [show (((i:ℝ)+j)*h*s+((i:ℝ)+ -j)*h*s)/2 = (i:ℝ)*h*s by ring,
      show (((i:ℝ)+j)*h*s-((i:ℝ)+ -j)*h*s)/2 = (j:ℝ)*h*s by ring]
    ring
  rw [←add.unique alt]
  exact sm.hasSum

#print axioms jumpMode_shift
end KiwiLean.R033
