module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverRestriction

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem saturated_basis_downcut (M : Matroid E) {F G B : Set E} (hFM : F⊆M.E) (hGF : G⊆F) :
    (M ↾ F).IsBasis ((B∩F)∩G) G ↔ M.IsBasis (B∩G) G := by
  have E' : (B∩F)∩G=B∩G := by
    ext x; have h := @hGF x; simp only [mem_inter_iff]; tauto
  rw [E']
  constructor
  · intro h
    have H := h.isBase_restrict
    rw [M.restrict_restrict_eq hGF] at H
    exact (isBase_restrict_iff (hGF.trans hFM)).mp H
  · exact fun h=>h.isBasis_restrict_of_subset hGF

theorem lift_active_minor_bases {J : Type*} (S L : Matroid E) (F : Set E)
    (hF : F⊆S.E) (C : J→Set E) (hC : ∀ i,C i⊆F) (hL : L.E=F)
    (hB : ∀ X, L.IsBase X ↔ (S ↾ F).IsBase X ∧
      ∀ i,(S ↾ F).IsBasis (X∩C i) (C i)) :
    let R := S ／ F
    let h : Disjoint L.E R.E := by rw [hL,contract_ground]; exact disjoint_sdiff_right
    ∀ B,
      (L.disjointSum R h).IsBase B ↔
        S.IsBase B ∧ S.IsBasis (B∩F) F ∧ ∀ i,S.IsBasis (B∩C i) (C i) := by
  intro R h B
  have g : L.E∪R.E=S.E := by
    change L.E ∪ (S ／ F).E=S.E
    rw [hL,contract_ground,union_comm,sdiff_union_of_subset hF]
  rw [disjointSum_isBase_iff,g,hL,hB]
  by_cases H : B⊆S.E
  · have K : B∩R.E=B\F := by
      change B∩(S ／ F).E = _
      rw [contract_ground]
      ext x; have z := @H x; simp only [mem_sdiff,mem_inter_iff]; tauto
    rw [K, and_iff_left H]
    simp only [saturated_basis_downcut S hF (hC _)]
    have hPair := saturated_base_iff_minor_pair S (U:=B) hF
    change ((S ↾ F).IsBase (B∩F) ∧ (∀ i,S.IsBasis (B∩C i) (C i))) ∧
      (S ／ F).IsBase (B\F) ↔ _
    tauto
  · exact ⟨fun h=>False.elim (H h.2.2),fun h=>False.elim (H h.1.subset_ground)⟩

#print axioms lift_active_minor_bases
end KiwiLean.Speyer.Structure.Penultimate
