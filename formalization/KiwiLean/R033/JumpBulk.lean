import Mathlib.Analysis.Normed.Group.Tannery
import KiwiLean.R033.JumpCoeff
import KiwiLean.R033.JumpLocal

/-! The killed transition kernel is bounded by the unrestricted coefficients and converges to them in the bulk. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem jumpCoeff_range {h : ℝ} (hp : 0 < h) (m : ℕ) (i : ℤ) :
    jumpCoeff h m i ∈ Icc (0:ℝ) 1 := by
  induction m generalizing i with
  | zero =>
    rw [jumpCoeff_zero hp]
    split <;> simp
  | succ m ih =>
    have sm := jumpCoeff_step hp m i
    exact ⟨hasSum_le (fun j => mul_nonneg (jumpWeight_pos hp _).le (ih (i+j)).1) hasSum_zero sm,
      hasSum_le (fun j => mul_le_of_le_one_right (jumpWeight_pos hp _).le (ih (i+j)).2)
        sm (jumpWeight_sum hp)⟩

theorem localEntry_range (r : JumpRoot) {h : ℝ} (hp : 0 < h) (m : ℕ) (i : ℤ) :
    localEntry r h m i ∈ Icc 0 (jumpCoeff h m i) := by
  induction m generalizing i with
  | zero =>
    rw [localEntry_zero,jumpCoeff_zero hp]
    split <;> simp
  | succ m ih =>
    by_cases p : offsetIndex r i
    · have sm := localEntry_step r h m p
      refine ⟨hasSum_le (fun j => mul_nonneg (jumpWeight_pos hp _).le (ih (i+j)).1)
        hasSum_zero sm,hasSum_le ?_ sm (jumpCoeff_step hp m i)⟩
      exact fun j => mul_le_mul_of_nonneg_left (ih (i+j)).2 (jumpWeight_pos hp _).le
    rw [localEntry,dite_eq_right p]
    exact ⟨le_rfl,(jumpCoeff_range hp _ _).1⟩

def jumpDepth (r : JumpRoot) := min r.2.val (r.1 - 1 - r.2.val)

theorem jump_bulk_limit {h : ℝ} (hp : 0 < h) (m : ℕ) (i : ℤ) :
    Tendsto (fun r => localEntry r h m i) (comap jumpDepth atTop) (𝓝 (jumpCoeff h m i)) := by
  induction m generalizing i with
  | zero =>
    simp only [jumpCoeff_zero hp,localEntry_zero]
    exact tendsto_const_nhds
  | succ m ih =>
    let F := fun (r : JumpRoot) (j : ℤ) => jumpWeight h j.natAbs * localEntry r h m (i+j)
    let g := fun j : ℤ => jumpWeight h j.natAbs * jumpCoeff h m (i+j)
    have lim (j : ℤ) : Tendsto (fun r => F r j) (comap jumpDepth atTop) (𝓝 (g j)) :=
      (ih (i+j)).const_mul _
    have bd (r : JumpRoot) (j : ℤ) : ‖F r j‖ ≤ jumpWeight h j.natAbs := by
      obtain ⟨le,hi⟩ := localEntry_range r hp m (i+j)
      have p := jumpWeight_pos hp j.natAbs
      unfold F
      rw [Real.norm_of_nonneg (mul_nonneg p.le le)]
      exact mul_le_of_le_one_right p.le (hi.trans (jumpCoeff_range hp _ _).2)
    have T := tendsto_tsum_of_dominated_convergence (jumpWeight_sum hp).summable lim
      (Eventually.of_forall bd)
    rw [show ∑' j, g j = jumpCoeff h (m+1) i from (jumpCoeff_step hp m i).tsum_eq] at T
    refine T.congr' (eventually_comap.mpr ?_)
    filter_upwards [eventually_ge_atTop i.natAbs] with k hk r eq
    have p : offsetIndex r i := by
      unfold jumpDepth at eq
      refine ⟨⟨((r.2.val:ℤ)+i).toNat,by omega⟩,?_⟩
      simp only
      omega
    exact (localEntry_step r h m p).tsum_eq

#print axioms jump_bulk_limit
end KiwiLean.R033
