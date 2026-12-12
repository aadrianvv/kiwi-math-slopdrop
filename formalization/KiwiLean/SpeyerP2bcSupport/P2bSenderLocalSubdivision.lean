module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverPureDefect

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem senderCut_full_ground (_N : Matroid E) {C : Set E→Prop}
    {F : Set E} (hF : C F) : C (Subtype.val '' (univ : Set F)) := by rwa [mark_subtype_image_univ]

noncomputable def senderLocalSubdivision (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hg : N.E=univ) (hN : ∀ i,N.IsNonloop i)
    {F : Set E} (hF : C F) (hFn : F.Nonempty) (h0 : ¬C ∅) :
    MarkSubdivision (N.comap (Subtype.val : F→E)) (fun X=>C (Subtype.val '' X))
      (senderCut_full_ground N hF) := by
  let L := N.comap (Subtype.val : F→E)
  have lg : L.E=univ := by rw [comap_ground_eq,hg,preimage_univ]
  have hL (i : F) : L.IsNonloop i := by
    change (N.comap Subtype.val).IsNonloop i
    rw [←indep_singleton,comap_indep_iff,image_singleton,indep_singleton]
    exact ⟨hN i.val,Subtype.val_injective.injOn⟩
  let : Nonempty F := hFn.to_subtype
  have pos : 0<zRank L univ := by
    let i : F := Classical.choice inferInstance
    have H := zRank_mono L (subset_univ ({i} : Set F))
    have K : zRank L ({i} : Set F)=1 := by simp [zRank,(hL i).eRk_eq]
    omega
  have size : 2≤Fintype.card (Option F) := by
    rw [Fintype.card_option]
    have K : 0<Fintype.card F := Fintype.card_pos
    omega
  exact buildMarkSubdivision L _ (cutOnSubtype_modular N C cut F) lg (senderCut_full_ground N hF)
    (by simpa only [image_empty] using h0) hL pos size

theorem sender_local_freeMarked_eq_reserve (M : Matroid E) {L H : Set E}
    (hLH : L⊆H) (hH : H⊆M.E) (hLn : L.Nonempty) (hn : ∀ i∈L,M.IsNonloop i) :
    let N := M.comap (Subtype.val : H→E)
    let F : Set H := Subtype.val ⁻¹' L
    Cells.rankTop (freeMarked (N.comap (Subtype.val : F→H)))=intrinsicReserve (M ↾ L) := by
  intro N F
  let A := N.comap (Subtype.val : F→H)
  obtain ⟨n,g,hg⟩ := nonempty_ground_chart L hLn
  have r (i : Fin (n+1)) : g i∈L := hg ▸ mem_range_self i
  let f (i : Fin (n+1)) : F := ⟨⟨g i,hLH (r i)⟩,r i⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h=>g.injective (congrArg (fun z : F=>z.val.val) h),fun i=>?_⟩
    have K : i.val.val∈range g := hg.symm ▸ i.property
    obtain ⟨j,h⟩ := K
    exact ⟨j,Subtype.ext (Subtype.ext h)⟩
  have ng : N.E=univ := by rw [comap_ground_eq]; exact Set.eq_univ_of_forall (fun i=>hH i.property)
  have ag : A.E=univ := by rw [comap_ground_eq,ng,preimage_univ]
  have hA (i : F) : A.IsNonloop i := by
    change ((M.comap (Subtype.val : H→E)).comap (Subtype.val : F→H)).IsNonloop i
    rw [←indep_singleton,comap_indep_iff,image_singleton,comap_indep_iff,image_singleton,indep_singleton]
    exact ⟨⟨hn _ i.property,Subtype.val_injective.injOn⟩,Subtype.val_injective.injOn⟩
  have hp : 0<zRank A univ := by
    have K := zRank_mono A (subset_univ ({f 0} : Set F))
    have R : zRank A ({f 0} : Set F)=1 := by simp [zRank,(hA (f 0)).eRk_eq]
    omega
  have HR := reserve_freeMarked_chart A ag hA hp f hf
  have K : A.comap f=(M ↾ L).comap g := by
    apply Matroid.ext_indep
    · rw [comap_ground_eq,ag,preimage_univ,chart_ground (M ↾ L) g hg]
    · intro I _
      change (((M.comap (Subtype.val : H→E)).comap (Subtype.val : F→H)).comap f).Indep I ↔ _
      rw [comap_indep_iff,comap_indep_iff,comap_indep_iff,comap_indep_iff,image_image,image_image,
        restrict_indep_iff]
      have hI : g '' I⊆L := hg ▸ image_subset_range _ _
      change (((M.Indep (g '' I) ∧ _) ∧ _) ∧ _) ↔ (M.Indep (g '' I) ∧ _) ∧ _
      exact ⟨fun h=>⟨⟨h.1.1.1,hI⟩,g.injective.injOn⟩,
        fun h=>⟨⟨⟨h.1.1,Subtype.val_injective.injOn⟩,Subtype.val_injective.injOn⟩,hf.1.injOn⟩⟩
  rw [K] at HR
  have KL (i : E) (hi : i∈(M ↾ L).E) : (M ↾ L).IsNonloop i :=
    restrict_isNonloop_iff.mpr ⟨hn i hi,hi⟩
  exact HR.trans (intrinsicReserve_eq_chart (M ↾ L) g hg KL).symm

#print axioms sender_local_freeMarked_eq_reserve
end KiwiLean.Speyer.Structure.Penultimate
