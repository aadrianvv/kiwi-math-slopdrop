import KiwiLean.R033.GridOrdering
import KiwiLean.R033.GridSecondDifference

/-! Simultaneous second differences leave the endpoint equations
unchanged and charge a determinant factor (n+1)/4^n. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Matrix
variable {n : ℕ}

def gridReduction (n : ℕ) : Matrix (Fin 2 ⊕ Fin n) (Fin (n+2)) ℝ :=
  .of fun u j => Sum.elim
    (fun i => if gridEdge n i = j then 1 else 0)
    (fun i => ((if gridMiddle i = j then 2 else 0) - (if gridBefore i = j then 1 else 0) -
      (if gridAfter i = j then 1 else 0))/4) u

theorem gridReduction_left (n : ℕ) (h : ℝ) :
    gridSystem n h = ((gridReduction n) * signGridMatrix (n+2) h).submatrix id (gridOrder n) := by
  ext i u
  rw [submatrix_apply,id_eq,mul_apply]
  cases i with
  | inl i =>
    simp [gridSystem_inl,gridReduction,ite_mul]
  | inr i =>
    rw [gridSystem_inr]
    refine (gridMatrix_interior (i := gridBefore i) (j := gridMiddle i) (k := gridAfter i)
      rfl rfl h (gridOrder n u)).symm.trans ?_
    simp only [gridReduction,of_apply,Sum.elim_inr,div_mul_eq_mul_div,←Finset.sum_div,
      sub_mul,ite_mul,zero_mul,one_mul,Finset.sum_sub_distrib,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]

def gridOrderedReduction (n : ℕ) := (gridReduction n).submatrix id (gridOrder n)

theorem gridReduction_edge (n : ℕ) :
    (gridOrderedReduction n).toBlocks₁₁ = 1 := by
  ext i j
  change (if gridEdge n i = gridEdge n j then (1:ℝ) else 0) = _
  simp [one_apply,gridEdge_injective.eq_iff]

theorem gridReduction_off (n : ℕ) :
    (gridOrderedReduction n).toBlocks₁₂ = 0 := by
  ext i j
  change (if gridEdge n i = gridMiddle j then (1:ℝ) else 0) = 0
  exact ite_eq_right (gridEdge_ne_middle _ _)

theorem gridReduction_interior (n : ℕ) :
    (gridOrderedReduction n).toBlocks₂₂ = (1/4:ℝ) • gridSecond n := by
  ext i j
  change ((if gridMiddle i = gridMiddle j then (2:ℝ) else 0) -
      (if gridBefore i = gridMiddle j then 1 else 0) -
      (if gridAfter i = gridMiddle j then 1 else 0))/4 = _
  have g : gridAfter i = gridMiddle j ↔ j.val = i.val+1 := by
    simp only [gridAfter,gridMiddle,Fin.ext_iff]
    omega
  have b : gridBefore i = gridMiddle j ↔ i.val = j.val+1 := by simp [gridBefore,gridMiddle]
  simp only [g,b,gridMiddle_injective.eq_iff,gridSecond,Matrix.smul_apply,smul_eq_mul,of_apply]
  ring

theorem gridReduction_det (n : ℕ) :
    (gridOrderedReduction n).det = (1/4:ℝ)^n * ((n:ℝ)+1) := by
  conv_lhs => arg 1; rw [←fromBlocks_toBlocks (gridOrderedReduction n)]
  rw [gridReduction_edge,gridReduction_off,gridReduction_interior,det_fromBlocks_zero₁₂,
    det_one,one_mul,det_smul,Fintype.card_fin,gridSecond_det]

theorem gridSystem_det (n : ℕ) (h : ℝ) :
    (gridSystem n h).det = (1/4:ℝ)^n * ((n:ℝ)+1) * (signGridMatrix (n+2) h).det := by
  rw [gridReduction_left,←submatrix_mul_equiv _ _ id (gridOrder n) (gridOrder n),
    det_mul,det_submatrix_equiv_self,←gridReduction_det]
  rfl

#print axioms gridSystem_det
end KiwiLean.R033
