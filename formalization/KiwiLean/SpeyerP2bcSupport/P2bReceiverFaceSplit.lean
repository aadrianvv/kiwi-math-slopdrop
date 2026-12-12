module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverExpose

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators
variable {E : Type} [Finite E]

theorem saturated_base_iff_minor_pair (M : Matroid E) {X U : Set E} (hX : X⊆M.E) :
    M.IsBase U ∧ M.IsBasis (U∩X) X ↔
      (M ↾ X).IsBase (U∩X) ∧ (M ／ X).IsBase (U\X) := by
  rw [Matroid.isBase_restrict_iff hX]
  have sp : (U\X) ∪ (U∩X) = U := by ext x; simp
  constructor
  · rintro ⟨hu,h⟩
    refine ⟨h,?_⟩
    rw [←isBasis_ground_iff,contract_ground]
    apply hu.isBasis_ground.contract_isBasis h
    simpa only [sp] using hu.indep
  · rintro ⟨h,hr⟩
    have ind : M.Indep U := by
      have K := (h.contract_indep_iff.mp hr.indep).1
      rwa [sp] at K
    have ra := zRank_contract_add M hX (Subset.rfl : M.E\X⊆M.E\X)
    rw [sdiff_union_of_subset hX] at ra
    have ha := zRank_eq_zCard_of_basis h
    have hb := zRank_eq_zCard_of_basis hr.isBasis_ground
    rw [contract_ground] at hb
    have card := ncard_union_eq (disjoint_sdiff_left.mono_right inter_subset_right :
      Disjoint (U\X) (U∩X))
    rw [sp] at card
    have ca : zCard U = zCard (U\X) + zCard (U∩X) := by
      simp only [zCard_ncard]
      exact_mod_cast card
    rw [←isBasis_ground_iff]
    exact ⟨basis_of_indep_card_eq ind ind.subset_ground Subset.rfl (by omega),h⟩


theorem expose_rank_saturation_split (M : Matroid E) (X : Set E) (hX : X⊆M.E) (s : E → ℝ) :
    ∃ (t : E → ℝ)
      (hd : Disjoint (maximizingFaceMatroid (M ↾ X) s).E
        (maximizingFaceMatroid (M ／ X) s).E),
      maximizingFaceMatroid M t =
        (maximizingFaceMatroid (M ↾ X) s).disjointSum
          (maximizingFaceMatroid (M ／ X) s) hd := by
  classical
  let L := M ↾ X
  let R := M ／ X
  have hd : Disjoint L.E R.E := by
    change Disjoint (M ↾ X).E (M ／ X).E
    rw [restrict_ground_eq,contract_ground]
    exact disjoint_sdiff_right
  have hd' : Disjoint (maximizingFaceMatroid L s).E (maximizingFaceMatroid R s).E := hd
  obtain ⟨t,ht⟩ := expose_saturated_then_maximum M X hX s
  refine ⟨t,hd',?_⟩
  have ground : (L.disjointSum R hd).E=M.E := by
    rw [disjointSum_ground_eq]
    change (M ↾ X).E ∪ (M ／ X).E=M.E
    rw [restrict_ground_eq,contract_ground,union_comm,sdiff_union_of_subset hX]
  have bases (U : Set E) : (L.disjointSum R hd).IsBase U ↔ M.IsBase U ∧ M.IsBasis (U∩X) X := by
    have hg : L.E ∪ R.E = M.E := by rw [disjointSum_ground_eq] at ground; exact ground
    rw [disjointSum_isBase_iff,hg]
    suffices H : (L.IsBase (U∩L.E) ∧ R.IsBase (U∩R.E) ∧ U⊆M.E) ↔
      (M ↾ X).IsBase (U∩X) ∧ (M ／ X).IsBase (U\X) from
        H.trans (saturated_base_iff_minor_pair M hX).symm
    by_cases hU : U⊆M.E
    · have heq : U∩R.E=U\X := by
        change U∩(M ／ X).E=_
        rw [contract_ground]
        ext x
        have h := @hU x
        simp only [mem_inter_iff,mem_sdiff]
        tauto
      simp only [heq,L,restrict_ground_eq,hU,and_true]
      rfl
    · rw [←saturated_base_iff_minor_pair M hX]
      exact ⟨fun h=>False.elim (hU h.2.2),fun h=>False.elim (hU h.1.subset_ground)⟩
  apply Matroid.ext_isBase
  · change M.E=((maximizingFaceMatroid L s).disjointSum (maximizingFaceMatroid R s) hd').E
    rw [disjointSum_ground_eq]
    rw [disjointSum_ground_eq] at ground
    exact ground.symm
  intro U _
  rw [ht]
  have hm : (maximizingFaceMatroid (L.disjointSum R hd) s).IsBase U ↔
      M.IsBase U ∧ M.IsBasis (U∩X) X ∧ (∀ V, M.IsBase V → M.IsBasis (V∩X) X →
        baseScore s V≤baseScore s U) := by
    change ((L.disjointSum R hd).IsBase U ∧ ∀ V,(L.disjointSum R hd).IsBase V →
      baseScore s V≤baseScore s U) ↔ _
    simp only [bases, and_imp]
    tauto
  rw [←hm]
  constructor
  · intro hu
    obtain ⟨A,B,hA,hB,_,hU⟩ := hu.1.eq_union_image_of_disjointSum
    rw [hU] at hu ⊢
    obtain ⟨ha,hb⟩ := (maximizing_disjointSum_iff L R hd s hA hB).mp hu
    exact base_disjointSum_union_explicit (maximizingFaceMatroid L s)
      (maximizingFaceMatroid R s) hd' ha hb
  · intro hu
    obtain ⟨A,B,hA,hB,_,hU⟩ := hu.eq_union_image_of_disjointSum
    rw [hU]
    exact (maximizing_disjointSum_iff L R hd s hA.1 hB.1).mpr ⟨hA,hB⟩

#print axioms expose_rank_saturation_split
end KiwiLean.Speyer.Structure.Penultimate
