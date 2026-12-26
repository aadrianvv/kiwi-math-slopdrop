import KiwiLean.R033.GridDirichlet
import KiwiLean.R033.GridReduction
import KiwiLean.R033.GridBoundaryRows

/-! Replace the first two columns by the harmonic extensions of the
endpoint basis vectors. This triangular operation has determinant one,
and leaves an explicit two by two boundary block. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Matrix
variable {n : ℕ} {h : ℝ} {v : Fin (n+2) → ℝ}

def gridLift (v : Fin (n+2) → ℝ) (a : Fin 2) (j : Fin (n+2)) :=
  if a = 0 then v j else v j.rev

def gridEliminate (v : Fin (n+2) → ℝ) : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℝ :=
  .of fun i k => Sum.elim (fun a => gridLift v a (gridOrder n i))
    (fun j => (1 : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℝ) i (.inr j)) k

theorem gridEliminate_det (first : v 0 = 1) (last : v (Fin.last (n+1)) = 0) :
    (gridEliminate v).det = 1 := by
  have a : (gridEliminate v).toBlocks₁₁ = 1 := by
    ext i j
    change gridLift v j (gridEdge n i) = _
    fin_cases i <;> fin_cases j <;> simp [gridLift,gridEdge,first,last,one_apply]
  have b : (gridEliminate v).toBlocks₁₂ = 0 := by
    ext i j
    change (1 : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℝ) (.inl i) (.inr j) = 0
    simp [one_apply]
  have d : (gridEliminate v).toBlocks₂₂ = 1 := by
    ext i j
    change (1 : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℝ) (.inr i) (.inr j) = _
    simp [one_apply]
  conv_lhs => arg 1; rw [←fromBlocks_toBlocks (gridEliminate v)]
  rw [a,b,d,det_fromBlocks_zero₁₂,det_one,det_one,one_mul]

theorem gridEliminate_walk (h : ℝ) (v : Fin (n+2) → ℝ) :
    (gridSystem n h * gridEliminate v).toBlocks₂₂ = 1 - jumpMatrix n h := by
  rw [←gridSystem_walk]
  ext i j
  change (gridSystem n h * gridEliminate v) (.inr i) (.inr j) = _
  rw [mul_apply]
  change (∑ k, gridSystem n h (.inr i) k *
    (1 : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℝ) k (.inr j)) = gridSystem n h (.inr i) (.inr j)
  rw [←Matrix.mul_apply,Matrix.mul_one]

theorem gridEliminate_zero (a : gridHarmonic h v) :
    (gridSystem n h * gridEliminate v).toBlocks₂₁ = 0 := by
  ext i j
  have b : gridHarmonic h (gridLift v j) := by
    by_cases e : j = 0
    · unfold gridLift
      simp only [e,ite_true]
      exact a
    · unfold gridLift
      simp only [e,ite_false]
      exact a.rev
  change (gridSystem n h * gridEliminate v) (.inr i) (.inl j) = 0
  rw [mul_apply]
  let f := fun u => (if gridMiddle i = u then (1:ℝ) else 0) -
    jumpMatrix (n+2) h (gridMiddle i) u
  change ∑ k, f (gridOrder n k) * gridLift v j (gridOrder n k) = 0
  rw [Equiv.sum_comp (gridOrder n) (fun u => f u * gridLift v j u)]
  unfold f
  simp only [sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact sub_eq_zero.mpr (b i)

def gridResponse (h : ℝ) (v : Fin (n+2) → ℝ) (i : Fin 2) : ℝ :=
  (signGridMatrix (n+2) h *ᵥ v) (gridEdge n i)

theorem gridResponse_rev (h : ℝ) (v : Fin (n+2) → ℝ) (i : Fin 2) :
    gridResponse h (fun j => v j.rev) i = gridResponse h v i.rev := by
  have e : (gridEdge n i).rev = gridEdge n i.rev := by
    fin_cases i <;> simp [gridEdge,Fin.rev,Fin.ext_iff]
  unfold gridResponse
  rw [←e]
  simp only [mulVec,dotProduct]
  rw [←Equiv.sum_comp Fin.revPerm (fun j => signGridMatrix (n+2) h (gridEdge n i).rev j * v j)]
  simp only [show (Fin.revPerm : Fin (n+2) → Fin (n+2)) = Fin.rev from rfl,gridMatrix_rev]

theorem gridEliminate_edge (h : ℝ) (v : Fin (n+2) → ℝ) :
    (gridSystem n h * gridEliminate v).toBlocks₁₁.det =
      (gridResponse h v 0 + gridResponse h v 1) * (gridResponse h v 0 - gridResponse h v 1) := by
  have e (i j : Fin 2) :
      (gridSystem n h * gridEliminate v).toBlocks₁₁ i j = gridResponse h (gridLift v j) i := by
    change (gridSystem n h * gridEliminate v) (.inl i) (.inl j) = _
    rw [mul_apply]
    exact Equiv.sum_comp (gridOrder n)
      (fun a => signGridMatrix (n+2) h (gridEdge n i) a * gridLift v j a)
  have f : gridLift v 0 = v := by funext i; simp [gridLift]
  have g : gridLift v 1 = fun i => v i.rev := by funext i; simp [gridLift]
  rw [det_fin_two,e,e,e,e,f,g,gridResponse_rev,gridResponse_rev,
    show (0 : Fin 2).rev = 1 by decide,show (1 : Fin 2).rev = 0 by decide]
  ring

theorem gridSystem_schur (a : gridHarmonic h v) (first : v 0 = 1)
    (last : v (Fin.last (n+1)) = 0) :
    (gridSystem n h).det =
      ((gridResponse h v 0 + gridResponse h v 1) * (gridResponse h v 0 - gridResponse h v 1)) *
        (1 - jumpMatrix n h).det := by
  rw [←mul_one (gridSystem n h).det,←gridEliminate_det first last,←det_mul]
  conv_lhs => arg 1; rw [←fromBlocks_toBlocks (gridSystem n h * gridEliminate v)]
  rw [gridEliminate_zero a,det_fromBlocks_zero₂₁,gridEliminate_edge,gridEliminate_walk]

#print axioms gridSystem_schur
end KiwiLean.R033
