module

public import KiwiLean.SpeyerP2bcSupport.P2cRankSixMaskLaws

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped Classical ENat BigOperators
variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem normalized_eleven_ground (M : Matroid E) (P : ElevenCircuitPattern M)
    (F : NormalizedEleven M P) : Set.range F.numbering⊆M.E := by
  have H : Set.range F.numbering=selected11 F.numbering 2047 := by
    unfold selected11
    rw [show mask11 2047=Finset.univ by decide,Finset.coe_univ,Set.image_univ]
  rw [H,←selected11_union F.numbering (m:=255) (n:=1792) (by decide),
    ←selected11_union F.numbering (m:=31) (n:=224) (by decide),F.numberedA,F.numberedB,F.numberedC]
  exact union_subset (union_subset P.Ccir.subset_ground P.Aind.subset_ground) P.Bind.subset_ground

theorem small_ground_sets_indep (M : Matroid E) (hm : CircuitConnected M)
    (h2 : ∀ A B, ¬ProperTwoSeparation M A B) (hN : 4≤ M.E.ncard)
    {X : Set E} (hX : X⊆M.E) (hc : X.ncard≤2) : M.Indep X := by
  by_contra hn
  obtain ⟨C,hCX,hC⟩ := ((not_indep_iff hX).mp hn).exists_isCircuit_subset
  have hcard := (Set.ncard_le_ncard hCX).trans hc
  by_cases h : C.ncard=2
  · exact no_two_circuit_in_three_connected M hm h2 hN h hC
  · obtain ⟨i,hi⟩ := hC.nonempty
    have H := Set.eq_of_subset_of_ncard_le (singleton_subset_iff.mpr hi) (by rw [ncard_singleton]; omega)
    have hI := (connected_nonloop_and_noncoloop M hm (by omega) (hC.subset_ground hi)).1.indep
    exact hC.not_indep (H ▸ hI)

theorem no_long_local_mask (M : Matroid E) (f : Fin 11↪E) (hg : Set.range f⊆M.E)
    (hS : ∀ C,M.IsCircuit C→C.ncard≤5) {s k : ℕ} (hcard : (mask11 s).card=k)
    (hk : k=6 ∨ k=7) :
    M.Indep (selected11 f s) ∨ ∃ i∈mask11 s,M.Dep (selected11 f s\{f i}) := by
  by_cases h : M.Indep (selected11 f s)
  · exact Or.inl h
  · right
    have hG : selected11 f s⊆M.E := (Set.image_subset_range _ _).trans hg
    obtain ⟨D,hD,hDC⟩ := ((not_indep_iff hG).mp h).exists_isCircuit_subset
    have hsz := hS D hDC
    obtain ⟨x,hx,hxD⟩ := not_subset.mp (show ¬selected11 f s⊆D from fun hd=> by
      have hh := Set.ncard_le_ncard hd
      rw [selected11_ncard,hcard] at hh
      omega)
    obtain ⟨i,hi,rfl⟩ := hx
    refine ⟨i,hi,?_⟩
    exact hDC.dep.superset (fun y hy=>⟨hD hy,fun eq=> hxD (eq ▸ hy)⟩) (sdiff_subset.trans hG)

def shortShoreMasks : Finset ℕ := {3,5,6,9,10,12,17,18,20,24}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem shortShore_masks_exhaustive :
    ∀ X ∈ (mask11 31).powersetCard 2, ∃ t∈shortShoreMasks, X=mask11 t := by
  decide

omit [Fintype E] in
theorem selected_short_shore_mask (f : Fin 11↪E) {T : Set E}
    (hT : T⊆selected11 f 31) (htwo : T.ncard=2) :
    ∃ t∈shortShoreMasks, T=selected11 f t := by
  let X := (mask11 31).filter (fun i=> f i∈T)
  have heq : f '' (X : Set (Fin 11))=T := by
    ext x; constructor
    · rintro ⟨i,hi,rfl⟩
      exact (Finset.mem_filter.mp hi).2
    · intro hx
      obtain ⟨i,hi,rfl⟩ := hT hx
      exact ⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩,rfl⟩
  have cX : X.card=2 := by
    rw [←htwo,←heq,Set.ncard_image_of_injective _ f.injective,Set.ncard_coe_finset]
  have hX : X∈(mask11 31).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,cX⟩
  obtain ⟨t,ht,eq⟩ := shortShore_masks_exhaustive X hX
  exact ⟨t,ht,by rw [←heq,selected11,eq]⟩

#print axioms no_long_local_mask
#print axioms selected_short_shore_mask
end KiwiLean.Speyer.Structure.Cells
