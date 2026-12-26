import KiwiLean.R033.GridDirichlet

/-! Dirichlet solution with endpoint values 1 and 0, obtained by
solving only on the interior. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Matrix
variable {n : ℕ} {h : ℝ}

theorem gridHarmonic_exists (n : ℕ) (hp : 0 < h) :
    ∃ v : Fin (n+2) → ℝ, gridHarmonic h v ∧ v 0 = 1 ∧ v (Fin.last (n+1)) = 0 := by
  let D := 1 - jumpMatrix n h
  let b := fun i : Fin n => jumpMatrix (n+2) h (gridMiddle i) 0
  let z := D⁻¹ *ᵥ b
  let u := fun i : Fin 2 => if i = 0 then (1:ℝ) else 0
  let v := fun i => Sum.elim u z ((gridOrder n).symm i)
  have f : v 0 = 1 := by
    change v (gridOrder n (.inl 0)) = 1
    simp only [v,Equiv.symm_apply_apply,Sum.elim_inl,u]
    simp
  have g : v (Fin.last (n+1)) = 0 := by
    change v (gridOrder n (.inl 1)) = 0
    simp only [v,Equiv.symm_apply_apply,Sum.elim_inl,u]
    simp
  have a : ∀ i, v (gridMiddle i) = z i := by
    intro i
    change v (gridOrder n (.inr i)) = z i
    simp only [v,Equiv.symm_apply_apply,Sum.elim_inr]
  have di : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp (jump_isUnit n hp)
  have dz : D *ᵥ z = b := by
    unfold z
    rw [mulVec_mulVec,mul_nonsing_inv _ di,one_mulVec]
  have eq (i j : Fin n) : jumpMatrix (n+2) h (gridMiddle i) (gridMiddle j) = jumpMatrix n h i j := by
    simp [jumpMatrix,gridMiddle,Nat.dist]
  refine ⟨v,?_,f,g⟩
  intro i
  have e := congrFun dz i
  rw [show D = 1 - jumpMatrix n h from rfl,sub_mulVec,one_mulVec,Pi.sub_apply] at e
  rw [a,sub_eq_iff_eq_add.mp e]
  simp only [mulVec,dotProduct]
  rw [←Equiv.sum_comp (gridOrder n) (fun j => jumpMatrix (n+2) h (gridMiddle i) j * v j),
    Fintype.sum_sum_type,Fin.sum_univ_two]
  simp only [gridOrder_inl,gridOrder_inr,a,eq,show gridEdge n 0 = 0 from rfl,
    show gridEdge n 1 = Fin.last (n+1) from rfl,f,g,mul_one,mul_zero,add_zero,b]

#print axioms gridHarmonic_exists
end KiwiLean.R033
