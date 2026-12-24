module

public import KiwiLean.SpeyerP2bcSupport.FreeInsertionArithmetic

@[expose] public section
namespace KiwiLean.Speyer.Structure
open Matroid Set
open scoped Classical

theorem finiteFullSum_rank {A B : Type*} [Finite A] [Finite B] (M : Matroid A) (N : Matroid B)
    (hM : M.E=univ) (hN : N.E=univ) (X : Set (A ⊕ B)) :
    (M.sum N).eRk X = M.eRk (Sum.inl ⁻¹' X) + N.eRk (Sum.inr ⁻¹' X) := by
  obtain ⟨U,hU⟩ := M.exists_isBasis (Sum.inl ⁻¹' X) (by simp [hM])
  obtain ⟨V,hV⟩ := N.exists_isBasis (Sum.inr ⁻¹' X) (by simp [hN])
  let J := Sum.inl '' U ∪ Sum.inr '' V
  have H : (M.sum N).IsBasis J X := by
    rw [Matroid.sum_isBasis_iff]
    simpa [J,preimage_union,Sum.inl_injective.preimage_image,Sum.inr_injective.preimage_image]
      using And.intro hU hV
  have D : Disjoint (Sum.inl '' U : Set (A ⊕ B)) (Sum.inr '' V) := by
    rw [Set.disjoint_left]
    rintro x ⟨i,_,rfl⟩ ⟨j,_,hj⟩
    cases hj
  rw [←H.encard_eq_eRk,←hU.encard_eq_eRk,←hV.encard_eq_eRk]
  change (Sum.inl '' U ∪ Sum.inr '' V).encard = _
  rw [encard_union_eq D,Sum.inl_injective.encard_image,Sum.inr_injective.encard_image]

noncomputable def addFreePoint {n : ℕ} (M : Matroid (Fin n)) : Matroid (Fin (n+1)) :=
  rankCap ((M.sum (Matroid.freeOn (univ : Set (Fin 1)))).comap
    ((finSumFinEquiv (m:=n) (n:=1)).symm : Fin (n+1) → Fin n ⊕ Fin 1)) M.eRank.toNat

theorem addFreePoint_ground {n : ℕ} (M : Matroid (Fin n)) (hM : M.E=univ) :
    (addFreePoint M).E=univ := by
  rw [addFreePoint,rankCap_ground]
  apply chart_ground
  have H : (M.sum (Matroid.freeOn (univ : Set (Fin 1)))).E = univ := by
    ext x; cases x <;> simp [hM]
  rw [H]
  exact ((finSumFinEquiv (m:=n) (n:=1)).symm).surjective.range_eq

theorem addFreePoint_eRk {n : ℕ} (M : Matroid (Fin n)) (hM : M.E=univ) (X : Set (Fin (n+1))) :
    (addFreePoint M).eRk X = min (M.eRank.toNat : ℕ∞)
      (M.eRk (Fin.castSucc ⁻¹' X) + if Fin.last n ∈ X then 1 else 0) := by
  rw [addFreePoint,rankCap_eRk,eRk_comap,finiteFullSum_rank _ _ hM (by simp)]
  congr 1
  have left : Sum.inl ⁻¹' ((finSumFinEquiv (m:=n) (n:=1)).symm '' X) = Fin.castSucc ⁻¹' X := by
    ext i
    change Sum.inl i ∈ (finSumFinEquiv (m:=n) (n:=1)).symm '' X ↔ _
    rw [Equiv.image_symm_eq_preimage]
    simp [finSumFinEquiv_apply_left,Fin.castSucc]
  have right : Sum.inr ⁻¹' ((finSumFinEquiv (m:=n) (n:=1)).symm '' X) =
      if Fin.last n ∈ X then univ else ∅ := by
    ext i
    have H : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    change Sum.inr 0 ∈ (finSumFinEquiv (m:=n) (n:=1)).symm '' X ↔ _
    rw [Equiv.image_symm_eq_preimage]
    have K : (finSumFinEquiv (m:=n) (n:=1)) (.inr 0) = Fin.last n := by
      exact (Equiv.symm_apply_eq _).mp finSumFinEquiv_symm_last |>.symm
    rw [mem_preimage,K]
    split <;> simp_all
  rw [left,right]
  congr 1
  split
  · have H := (Matroid.freeOn_isBasis_iff.mpr ⟨rfl,Subset.rfl⟩ :
      (Matroid.freeOn (univ : Set (Fin 1))).IsBasis univ univ).eRk_eq_encard
    simp at H ⊢
  · simp

#print axioms addFreePoint_eRk
end KiwiLean.Speyer.Structure
