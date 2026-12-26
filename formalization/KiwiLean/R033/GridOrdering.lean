import KiwiLean.R033.SignGridRows
import KiwiLean.R033.JumpMatrix

/-! Move the two endpoints of a finite interval to the first block.
The interior equations then have the killed walk as their matrix. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Matrix
variable {n : ℕ}

def gridMiddle (i : Fin n) : Fin (n+2) := ⟨i.val+1,by omega⟩
def gridBefore (i : Fin n) : Fin (n+2) := ⟨i.val,by omega⟩
def gridAfter (i : Fin n) : Fin (n+2) := ⟨i.val+2,by omega⟩
def gridEdge (n : ℕ) (i : Fin 2) : Fin (n+2) :=
  if i = 0 then 0 else Fin.last (n+1)

theorem gridMiddle_injective : Function.Injective (gridMiddle (n := n)) := by
  intro i j h
  simp [gridMiddle] at h
  exact Fin.ext h

theorem gridEdge_injective : Function.Injective (gridEdge n) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [gridEdge,Fin.ext_iff] at *

theorem gridEdge_ne_middle (i : Fin 2) (j : Fin n) :
    gridEdge n i ≠ gridMiddle j := by
  unfold gridEdge gridMiddle
  split <;> simp only [Ne,Fin.ext_iff,Fin.val_zero,Fin.val_last] <;> omega

theorem gridMiddle_rev (i : Fin n) : (gridMiddle i).rev = gridMiddle i.rev := by
  ext
  simp only [gridMiddle,Fin.val_rev]
  omega

theorem gridMiddle_or_end (i : Fin (n+2)) :
    i = 0 ∨ i = Fin.last (n+1) ∨ ∃ j : Fin n, i = gridMiddle j := by
  by_cases h : i = 0
  · exact Or.inl h
  by_cases g : i = Fin.last (n+1)
  · exact Or.inr (Or.inl g)
  simp only [Fin.ext_iff,Fin.val_zero,Fin.val_last] at h g
  exact Or.inr (Or.inr ⟨⟨i.val-1,by omega⟩,by ext; simp [gridMiddle]; omega⟩)

def gridOrder (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n+2) :=
  Equiv.ofBijective (Sum.elim (gridEdge n) gridMiddle) (by
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (gridEdge_injective h)
      · exact (gridEdge_ne_middle _ _ h).elim
      · exact (gridEdge_ne_middle _ _ h.symm).elim
      · exact congrArg Sum.inr (gridMiddle_injective h)
    · intro i
      rcases gridMiddle_or_end i with e|e|⟨j,e⟩
      · exact ⟨.inl 0,e.symm⟩
      · exact ⟨.inl 1,e.symm⟩
      · exact ⟨.inr j,e.symm⟩)

@[simp] theorem gridOrder_inl (n : ℕ) (i : Fin 2) :
    gridOrder n (.inl i) = gridEdge n i := rfl
@[simp] theorem gridOrder_inr (i : Fin n) :
    gridOrder n (.inr i) = gridMiddle i := rfl

def gridSystem (n : ℕ) (h : ℝ) :
    Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℝ :=
  .of fun i k => Sum.elim
    (fun j => signGridMatrix (n+2) h (gridEdge n j) (gridOrder n k))
    (fun j => (if gridMiddle j = gridOrder n k then 1 else 0) -
      jumpMatrix (n+2) h (gridMiddle j) (gridOrder n k)) i

theorem gridSystem_inl (h : ℝ) (i : Fin 2) (k : Fin 2 ⊕ Fin n) :
    gridSystem n h (.inl i) k = signGridMatrix (n+2) h (gridEdge n i) (gridOrder n k) := rfl

theorem gridSystem_inr (h : ℝ) (i : Fin n) (k : Fin 2 ⊕ Fin n) :
    gridSystem n h (.inr i) k = (if gridMiddle i = gridOrder n k then 1 else 0) -
      jumpMatrix (n+2) h (gridMiddle i) (gridOrder n k) := rfl

theorem gridSystem_walk (n : ℕ) (h : ℝ) :
    (gridSystem n h).toBlocks₂₂ = 1 - jumpMatrix n h := by
  ext i j
  change gridSystem n h (.inr i) (.inr j) = _
  rw [gridSystem_inr,gridOrder_inr,Matrix.sub_apply,one_apply]
  simp only [gridMiddle_injective.eq_iff]
  simp [jumpMatrix,gridMiddle,Nat.dist]

end KiwiLean.R033
