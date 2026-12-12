module

public import KiwiLean.SpeyerP2aFull

@[expose] public section
namespace KiwiLean.Speyer.Structure
open Matroid Set
open scoped Classical
variable {E : Type*} [Finite E]

noncomputable def rankCap (M : Matroid E) (k : ℕ) : Matroid E :=
  (IndepMatroid.ofFinite (Set.toFinite M.E) (fun I => M.Indep I ∧ I.ncard ≤ k)
    (by simp)
    (fun {_ _} h hIJ => ⟨h.1.subset hIJ,(Set.ncard_le_ncard hIJ).trans h.2⟩)
    (fun {I J} hI hJ hlt => by
      have h : I.encard < J.encard := by
        rw [←(Set.toFinite I).cast_ncard_eq,←(Set.toFinite J).cast_ncard_eq]
        exact_mod_cast hlt
      obtain ⟨e,he,hind⟩ := hI.1.augment hJ.1 h
      refine ⟨e,he.1,he.2,hind,?_⟩
      rw [Set.ncard_insert_of_notMem he.2]
      omega)
    (fun {_} h => h.1.subset_ground)).matroid

@[simp] theorem rankCap_ground (M : Matroid E) (k : ℕ) : (rankCap M k).E = M.E := rfl
@[simp] theorem rankCap_indep (M : Matroid E) (k : ℕ) (I : Set E) :
    (rankCap M k).Indep I ↔ M.Indep I ∧ I.ncard ≤ k := Iff.rfl

theorem rankCap_eRk (M : Matroid E) (k : ℕ) (X : Set E) :
    (rankCap M k).eRk X = min (k:ℕ∞) (M.eRk X) := by
  obtain ⟨I,hI⟩ := (rankCap M k).exists_isBasis' X
  have E := hI.encard_eq_eRk
  obtain ⟨hM,hk⟩ := (rankCap_indep M k I).mp hI.indep
  have hi : I.encard ≤ k := by
    rw [←(Set.toFinite I).cast_ncard_eq]
    exact_mod_cast hk
  apply le_antisymm
  · rw [← E,le_min_iff]
    exact ⟨hi,hM.encard_le_eRk_of_subset hI.subset⟩
  · obtain ⟨B,hB⟩ := M.exists_isBasis' X
    obtain ⟨J,hJB,hJ⟩ := Set.exists_subset_encard_eq
      (show min (k:ℕ∞) (M.eRk X) ≤ B.encard by rw [hB.encard_eq_eRk]; exact min_le_right _ _)
    have hJ' : J.ncard ≤ k := by
      have H : J.encard ≤ k := hJ.trans_le (min_le_left _ _)
      rw [←(Set.toFinite J).cast_ncard_eq] at H
      exact_mod_cast H
    rw [← hJ]
    exact ((rankCap_indep M k J).mpr ⟨hB.indep.subset hJB,hJ'⟩).encard_le_eRk_of_subset
      (hJB.trans hB.subset)

#print axioms rankCap_eRk
end KiwiLean.Speyer.Structure
