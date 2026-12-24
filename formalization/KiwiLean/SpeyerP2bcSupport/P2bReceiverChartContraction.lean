module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverPureDefect
public import KiwiLean.SpeyerP2bcSupport.P2bReceiverRelabelTop

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem receiver_subtype_contraction_eq_comap (M : Matroid E) {L H : Set E}
    (hLH : L⊆H) (hH : H⊆M.E) :
    (M.comap (Subtype.val : H→E)) ／ (Subtype.val ⁻¹' L) =
      ((M ↾ H) ／ L).comap (Subtype.val : H→E) := by
  let N := M.comap (Subtype.val : H→E)
  let F : Set H := Subtype.val ⁻¹' L
  let R := (M ↾ H) ／ L
  have g : N.E=univ := by rw [comap_ground_eq]; exact Set.eq_univ_of_forall (fun i=>hH i.property)
  have rg : R.E=H\L := by rw [contract_ground,restrict_ground_eq]
  have gg : (N ／ F).E=(R.comap (Subtype.val : H→E)).E := by
    rw [contract_ground]
    rw [g,comap_ground_eq,rg]
    ext i
    simp [F,mem_sdiff]
  apply matroid_eq_of_zRanks gg
  intro X hx
  have hx' : X⊆Fᶜ := by rwa [contract_ground,g,←compl_eq_univ_sdiff] at hx
  have K := receiver_subtype_contraction_rank M hLH hH X hx'
  change zRank (N ／ F) X=zRank (R.comap (Subtype.val : H→E)) X
  rw [K]
  have eq : R=(M ／ L) ↾ (H\L) := restrict_contract_eq_contract_restrict M hLH
  have sub : (Subtype.val '' X : Set E)⊆H\L := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i.property,hx' hi⟩
  rw [zRank,zRank,eRk_comap,eq,(M ／ L).restrict_eRk_eq sub]

omit [Fintype E] in
theorem clean_comap_of_ground_subset_range {F : Type} (M : Matroid E) (f : F ↪ E)
    (hf : M.E⊆range f) (hc : cleanGround M) :
    cleanGround (M.comap f) := by
  intro j hj
  have H := hc (f j) hj
  refine ⟨?_,fun h=>H.2 ?_⟩
  · rw [←indep_singleton,comap_indep_iff,image_singleton,indep_singleton]
    exact ⟨H.1,f.injective.injOn⟩
  · apply isColoop_iff_forall_mem_isBase.mpr
    intro B hB
    have e : f '' (f ⁻¹' B)=B := image_preimage_eq_of_subset (hB.subset_ground.trans hf)
    have K : (M.comap f).IsBase (f ⁻¹' B) := by
      rw [comap_isBase_iff,image_preimage_eq_of_subset hf,isBasis_ground_iff,e]
      exact ⟨hB,f.injective.injOn,preimage_mono hB.subset_ground⟩
    exact h.mem_of_isBase K

theorem sender_receiver_local_contraction_weight (M : Matroid E) {L H : Set E}
    (hLH : L⊆H) (hH : H⊆M.E) (hc : cleanGround ((M ↾ H) ／ L)) :
    Cells.rankTop ((M.comap (Subtype.val : H→E)) ／ (Subtype.val ⁻¹' L)) =
      Cells.rankTop ((M ↾ H) ／ L) := by
  let R := (M ↾ H) ／ L
  let f : H ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  have cover : R.E⊆range f := by
    rw [contract_ground,restrict_ground_eq]
    change H \ L⊆range (Subtype.val : H→E)
    rw [Subtype.range_coe]
    exact sdiff_subset
  have A := rankTop_mapEmbedding_all_clean (R.comap f) f (clean_comap_of_ground_subset_range R f cover hc)
  rw [show (R.comap f).mapEmbedding f=R from map_comap cover f.injective.injOn] at A
  rw [receiver_subtype_contraction_eq_comap M hLH hH]
  exact A.symm

#print axioms sender_receiver_local_contraction_weight
end KiwiLean.Speyer.Structure.Penultimate
