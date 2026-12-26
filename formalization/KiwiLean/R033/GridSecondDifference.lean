import KiwiLean.R033.SignGridRows
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block

/-! The tridiagonal second difference matrix has determinant n+1.
We difference the rows and columns of the identity plus a rank-one
matrix to avoid any division by pivots. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Matrix
def gridLower (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  .of fun i j => (if i = j then 1 else 0) - (if i.val = j.val+1 then 1 else 0)

def gridSecond (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  .of fun i j => (if i = j then 2 else 0) - (if i.val = j.val+1 then 1 else 0) -
    (if j.val = i.val+1 then 1 else 0)

def gridBase (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + replicateCol Unit (fun _ : Fin n => (1:ℝ)) * replicateRow Unit (fun _ : Fin n => (1:ℝ))

theorem gridBase_apply {n : ℕ} (i j : Fin n) :
    gridBase n i j = (if i = j then 1 else 0) + 1 := by
  simp [gridBase,mul_apply,one_apply]

theorem gridBase_det (n : ℕ) : (gridBase n).det = (n:ℝ)+1 := by
  simp [gridBase,det_one_add_replicateCol_mul_replicateRow,dotProduct,add_comm]

theorem gridLower_det (n : ℕ) : (gridLower n).det = 1 := by
  have t : (gridLower n).IsLowerTriangular := by
    intro i j h
    change i < j at h
    simp [gridLower,h.ne,show i.val ≠ j.val+1 by omega]
  rw [det_of_isLowerTriangular _ t]
  simp [gridLower]

theorem gridLower_sum {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    (∑ k, gridLower n i k * f k) =
      f i - if 0 < i.val then f ⟨i.val-1,by omega⟩ else 0 := by
  simp only [gridLower,of_apply,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  congr 1
  split
  next h =>
    let j : Fin n := ⟨i.val-1,by omega⟩
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left (show i.val = j.val+1 by dsimp [j]; omega)]
    · intro k _ hkj
      rw [ite_eq_right (show i.val ≠ k.val+1 by intro e; apply hkj; ext; dsimp [j]; omega)]
    · simp
  next h =>
    exact Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)

theorem gridSecond_factor (n : ℕ) :
    gridSecond n = gridLower n * gridBase n * (gridLower n)ᵀ := by
  ext i j
  rw [mul_apply]
  simp_rw [transpose_apply,mul_comm _ (gridLower n j _)]
  rw [gridLower_sum (fun k => (gridLower n * gridBase n) i k) j]
  have e (k) : (gridLower n * gridBase n) i k = gridBase n i k -
      if 0 < i.val then gridBase n ⟨i.val-1,by omega⟩ k else 0 := by
    rw [mul_apply]
    exact gridLower_sum (fun a => gridBase n a k) i
  simp only [e,gridBase_apply,gridSecond,of_apply,Fin.ext_iff]
  split_ifs <;> first | norm_num1; done | omega

theorem gridSecond_det (n : ℕ) : (gridSecond n).det = (n:ℝ)+1 := by
  rw [gridSecond_factor,det_mul,det_mul,det_transpose,gridLower_det,gridBase_det,one_mul,mul_one]

#print axioms gridSecond_det
end KiwiLean.R033
