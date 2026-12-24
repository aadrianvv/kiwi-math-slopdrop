import KiwiLean.S0047.CriticalHookInsertWords
import KiwiLean.S0047.CriticalHookSkewRelabel
import KiwiLean.S0047.CriticalHookIsolatedBlocks

/-! Isolated skew-box induction as an explicit genuine representation model.
The S_(r+1) orbit is r+1 copies of the old skew module; the action is the
usual permutation of positions with the stabilizer relabelling on each copy. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

def hop {r:ℕ} (j:Fin (r+1)) : Equiv.Perm (Fin (r+1)) := Equiv.swap 0 j
@[simp] lemma hop_zero {r:ℕ} (j:Fin (r+1)) : hop j 0=j := by simp [hop]
@[simp] lemma hop_self {r:ℕ} (j:Fin (r+1)) : hop j j=0 := by simp [hop]
@[simp] lemma hop_inv {r:ℕ} (j:Fin (r+1)) : (hop j)⁻¹=hop j := by simp [hop]

def cross {r:ℕ} (g:Equiv.Perm (Fin (r+1))) (j:Fin (r+1)) : Equiv.Perm (Fin r) :=
  (Equiv.Perm.decomposeFin (hop (g j)*g*hop j)).2
lemma cross_lift {r:ℕ} (g:Equiv.Perm (Fin (r+1))) (j:Fin (r+1)) :
    hop (g j)*liftZero (cross g j)=g*hop j := by
  have E:(hop (g j)*g*hop j) 0=0 := by simp
  have Z:=mul_inv_cancel (hop (g j))
  rw [hop_inv] at Z
  rw [cross,lifted_of_fix E,←mul_assoc,←mul_assoc,Z,one_mul]

section
variable {r:ℕ} {θ μ ν:YoungDiagram} (t:SkewTableau r θ μ)
  (s:SkewTableau (r+1) θ ν) (tail:∀j,(s j.succ).val=(t j).val)
  (row:∀j,(s j).val.1=(s 0).val.1 → j=0) (col:∀j,(s j).val.2=(s 0).val.2 → j=0)

def sourceFiber (j:Fin (r+1)) : (skewSpecht t).toSubmodule ≃ₗ[ℂ] positionOrbit (skewPolytabloid s) 0 j :=
  ((Submodule.equivMapOfInjective (insertRow (skewRow s 0)) (insertRow_injective _) (skewSpecht t).toSubmodule).trans
    (LinearEquiv.ofEq _ _ (fixed_fiber_is_skew t s tail col).symm)).trans
    ((fiberMove (skewPolytabloid s) 0 (hop j) 0).trans (LinearEquiv.ofEq _ _ (by rw [hop_zero])))

def slotModel : (Fin (r+1)→(skewSpecht t).toSubmodule) ≃ₗ[ℂ] (skewSpecht s).toSubmodule :=
  (LinearEquiv.piCongrRight (fun j=>sourceFiber t s tail col j)).trans
    (splitPositions _ 0 (isolated_poly_mem s 0 row col))

include tail row col in
lemma slotModel_val (f:Fin (r+1)→(skewSpecht t).toSubmodule) :
    (slotModel t s tail row col f).val =
    ∑j,wordRep _ _ (hop j) (insertRow (skewRow s 0) (f j).val) := rfl

include tail row col in
/-- Literal right-coset induction action on the genuine orbit, not just
a count of dimensions. -/
theorem slotModel_action (g:Equiv.Perm (Fin (r+1))) (f:Fin (r+1)→(skewSpecht t).toSubmodule) :
    (skewSpecht s).toRepresentation g (slotModel t s tail row col f)=
    slotModel t s tail row col
       (fun j=>(skewSpecht t).toRepresentation (cross g (g.symm j)) (f (g.symm j))) := by
  apply Subtype.ext
  change wordRep _ _ g (slotModel t s tail row col f).val=_
  rw [slotModel_val,slotModel_val,map_sum]
  rw [←Equiv.sum_comp g (fun j:Fin (r+1)=>wordRep _ _ (hop j)
    (insertRow (skewRow s 0) (((skewSpecht t).toRepresentation (cross g (g.symm j)) (f (g.symm j))).val)))]
  apply Finset.sum_congr rfl;intro j _
  simp only [Equiv.symm_apply_apply]
  change wordRep _ _ g (wordRep _ _ (hop j) (insertRow _ _))=
    wordRep _ _ (hop (g j)) (insertRow _ (wordRep _ _ (cross g j) (f j).val))
  rw [←insertRow_comm,←Module.End.mul_apply,←map_mul,←Module.End.mul_apply,←map_mul,cross_lift]
end

/-- The actual, canonical skew modules of a linked pair satisfy the isolated
dimension formula. -/
theorem isolated_skew_finrank {m r:ℕ} (p:Level m r) (q:Level m (r+1)) (h:Link p q) :
    Module.finrank ℂ (skewSpecht (skewEnumeration q)).toSubmodule=
      (r+1)*Module.finrank ℂ (skewSpecht (skewEnumeration p)).toSubmodule := by
  let t:=skewEnumeration p
  obtain ⟨s,tail,row,col⟩:=adapted_enumeration p q t h
  rw [skewSpecht_eq (skewEnumeration q) s,←(slotModel t s tail row col).finrank_eq,Module.finrank_pi_fintype]
  simp [t]

#print axioms slotModel_action
#print axioms isolated_skew_finrank
end
end KiwiLean.S0047.CriticalHook
