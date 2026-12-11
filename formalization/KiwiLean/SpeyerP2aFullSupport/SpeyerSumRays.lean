module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerSumGeometry

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped BigOperators Classical MonoidAlgebra
variable {m n k : ℕ}

def joinBases (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1))
    (B : Set (Fin (m+1))) (C : Set (Fin (n+1))) : Set (Fin (k+1)) :=
  {j | Sum.elim (fun i => i∈B) (fun i => i∈C) (e.symm j)}

theorem joinBases_left (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1))
    (B : Set (Fin (m+1))) (C : Set (Fin (n+1))) :
    Sum.inl ⁻¹' (e ⁻¹' joinBases e B C) = B := by ext i; simp [joinBases]

theorem joinBases_right (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1))
    (B : Set (Fin (m+1))) (C : Set (Fin (n+1))) :
    Sum.inr ⁻¹' (e ⁻¹' joinBases e B C) = C := by ext i; simp [joinBases]

theorem joinBases_all (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1)) (D : Set (Fin (k+1))) :
    joinBases e (Sum.inl ⁻¹' (e ⁻¹' D)) (Sum.inr ⁻¹' (e ⁻¹' D)) = D := by
  ext j
  unfold joinBases
  obtain ⟨i,rfl⟩ := e.surjective j
  cases i <;> simp

theorem joinBases_isBase (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) {B : Set (Fin (m+1))} {C : Set (Fin (n+1))} :
    ((M.sum N).mapEquiv e).IsBase (joinBases e B C) ↔ M.IsBase B ∧ N.IsBase C := by
  rw [mapEquiv_isBase_iff,sum_isBase_iff,Equiv.image_symm_eq_preimage,joinBases_left,joinBases_right]

theorem joinBases_bit (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1))
    (B : Set (Fin (m+1))) (C : Set (Fin (n+1))) (j : Fin (k+1)) :
    bitVec (joinBases e B C) j = Sum.elim (bitVec B) (bitVec C) (e.symm j) := by
  obtain ⟨i,rfl⟩ := e.surjective j
  cases i <;> simp [bitVec,joinBases]

theorem joinBases_diff (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1)))
    {B B' : Set (Fin (m+1))} {C C' : Set (Fin (n+1))}
    (hB : M.IsBase B) (hC : N.IsBase C) (hB' : M.IsBase B') (hC' : N.IsBase C') :
    basisDiff ((M.sum N).mapEquiv e) ((joinBases_isBase e M N).mpr ⟨hB,hC⟩)
       ((joinBases_isBase e M N).mpr ⟨hB',hC'⟩) =
      joinVec e (basisDiff M hB hB',basisDiff N hC hC') := by
  apply Subtype.ext; funext j
  change bitVec (joinBases e B' C') j - bitVec (joinBases e B C) j =
    Sum.elim (bitVec B'-bitVec B) (bitVec C'-bitVec C) (e.symm j)
  rw [joinBases_bit,joinBases_bit]
  cases e.symm j <;> rfl

theorem joinBases_rays (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1)))
    {B : Set (Fin (m+1))} {C : Set (Fin (n+1))} (hB : M.IsBase B) (hC : N.IsBase C) :
    basisRays ((M.sum N).mapEquiv e) ((joinBases_isBase e M N).mpr ⟨hB,hC⟩) =
      joinReal e '' (basisRays M hB ×ˢ basisRays N hC) := by
  ext v
  constructor
  · rintro ⟨D,hD,rfl⟩
    have r := joinBases_all e D
    let B' := Sum.inl ⁻¹' (e ⁻¹' D)
    let C' := Sum.inr ⁻¹' (e ⁻¹' D)
    have hD' : ((M.sum N).mapEquiv e).IsBase (joinBases e B' C') := r.symm ▸ hD
    have h := (joinBases_isBase e M N).mp hD'
    refine ⟨(intRealEmbed m (basisDiff M hB h.1),intRealEmbed n (basisDiff N hC h.2)),
      ⟨⟨B',h.1,rfl⟩,⟨C',h.2,rfl⟩⟩,?_⟩
    have E := joinRootReal_comm e
      (Multiplicative.ofAdd (basisDiff M hB h.1), Multiplicative.ofAdd (basisDiff N hC h.2))
    change intRealEmbed k (joinVec e (basisDiff M hB h.1,basisDiff N hC h.2)) = joinReal e (intRealEmbed m (basisDiff M hB h.1),intRealEmbed n (basisDiff N hC h.2)) at E
    rw [←E]
    change intRealEmbed k (joinVec e (basisDiff M hB h.1,basisDiff N hC h.2)) = _
    rw [←joinBases_diff e M N hB hC h.1 h.2]
    congr 1
    apply Subtype.ext
    change bitVec (joinBases e B' C') - bitVec (joinBases e B C) = bitVec D-bitVec (joinBases e B C)
    rw [show joinBases e B' C' = D from r]
  · rintro ⟨⟨x,y⟩,⟨⟨B',hB',rfl⟩,⟨C',hC',rfl⟩⟩,rfl⟩
    refine ⟨_,(joinBases_isBase e M N).mpr ⟨hB',hC'⟩,?_⟩
    rw [joinBases_diff e M N hB hC hB' hC']
    exact (joinRootReal_comm e
      (Multiplicative.ofAdd (basisDiff M hB hB'), Multiplicative.ofAdd (basisDiff N hC hC'))).symm

#print axioms joinBases_rays
end KiwiLean.Speyer.Structure
