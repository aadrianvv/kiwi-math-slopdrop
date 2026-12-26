import Mathlib.Data.Nat.Dist
import KiwiLean.R033.JumpKernel

/-! The restriction of the lattice walk to a finite interval is strictly substochastic. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

def jumpMatrix (n : ℕ) (h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  .of fun i j => jumpWeight h (Nat.dist i.val j.val)

theorem jumpMatrix_row_lt (n : ℕ) {h : ℝ} (hp : 0 < h) (i : Fin n) :
    (∑ j, jumpMatrix n h i j) < 1 := by
  let e : Fin n ↪ ℤ := ⟨fun j => (j.val:ℤ) - i.val,fun j k he => by
    dsimp at he
    omega⟩
  let S := Finset.univ.map e
  have outside : (n:ℤ) ∉ S := by
    intro hn
    obtain ⟨k,_,eq⟩ := Finset.mem_map.mp hn
    change (k.val:ℤ) - i.val = n at eq
    omega
  have sm := jumpWeight_sum hp
  have upper := sm.summable.sum_le_tsum (insert (n:ℤ) S)
    (fun j _ => (jumpWeight_pos hp _).le)
  rw [sm.tsum_eq,Finset.sum_insert outside] at upper
  have eq : ∑ j, jumpMatrix n h i j = ∑ j ∈ S, jumpWeight h j.natAbs := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    change jumpWeight h (Nat.dist i.val j.val) = jumpWeight h ((j.val:ℤ) - i.val).natAbs
    congr 1
    unfold Nat.dist
    omega
  rw [eq]
  exact lt_of_lt_of_le (lt_add_of_pos_left _ (jumpWeight_pos hp _)) upper

#print axioms jumpMatrix_row_lt
end KiwiLean.R033
