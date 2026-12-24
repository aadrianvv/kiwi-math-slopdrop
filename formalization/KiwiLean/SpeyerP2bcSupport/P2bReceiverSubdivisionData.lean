module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverSenderForward
public import KiwiLean.SpeyerP2bcSupport.P2bReceiverCellIndex

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

structure MarkSubdivision (N : Matroid E) (C : Set E→Prop) (hAll : C (univ : Set E)) where
  model : ZeroCell N C hAll→Matroid (Option E)
  ground : ∀ i,(model i).E=univ
  clean : ∀ i,cleanGround (model i)
  polytope : ∀ i,matroidBasePolytope (model i)=zeroCellClosed N C hAll i
  sum_weight : let _ := Fintype.ofFinite (ZeroCell N C hAll)
    Cells.rankTop (freeMarked N)=∑ i,Cells.rankTop (model i)

noncomputable def buildMarkSubdivision (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hg : N.E=univ) (hAll : C (univ : Set E))
    (h0 : ¬C ∅) (hN : ∀ i,N.IsNonloop i) (hpos : 0<zRank N univ)
    (hsize : 2≤Fintype.card (Option E)) : MarkSubdivision N C hAll := by
  classical
  have P := zeroCells_sum N C cut hg hAll h0 hN hpos hsize
  let Q := Classical.choose P
  have hQ := Classical.choose_spec P
  exact ⟨Q,fun i=>(hQ.1 i).1,fun i=>(hQ.1 i).2.1,fun i=>(hQ.1 i).2.2,hQ.2⟩

theorem markSubdivision_nonzero_ambient {N : Matroid E} {C : Set E→Prop} {hAll : C (univ : Set E)}
    (D : MarkSubdivision N C hAll) (i : ZeroCell N C hAll)
    (hit : Cells.rankTop (D.model i)≠0) : Cells.rankTop (freeMarked N)≠0 := by
  let : Fintype (ZeroCell N C hAll) := Fintype.ofFinite _
  rw [D.sum_weight]
  have H : 0< Cells.rankTop (D.model i) := lt_of_le_of_ne (rankTop_nonneg _) hit.symm
  have J := Finset.single_le_sum (f:=fun i=>Cells.rankTop (D.model i))
    (fun j _=>rankTop_nonneg _) (Finset.mem_univ i)
  exact (H.trans_le J).ne'

omit [Fintype E] in
theorem comap_restrict_subtype_eq (M : Matroid E) (H : Set E) (hH : H⊆M.E) :
    (M ↾ H).comap (Subtype.val : H→E)=M.comap (Subtype.val : H→E) := by
  apply Matroid.ext_indep
  · rw [comap_ground_eq,comap_ground_eq,restrict_ground_eq]
    ext i
    exact ⟨fun _=>hH i.property,fun _=>i.property⟩
  · intro I _
    rw [comap_indep_iff,comap_indep_iff,restrict_indep_iff]
    have H' : (Subtype.val '' I : Set E)⊆H := by rintro x ⟨i,_,rfl⟩; exact i.property
    tauto

omit [Fintype E] in
theorem receiverCut_full_ground (M : Matroid E) (B H : Set E) :
    cutIsFull M B H (univ : Set H) := by
  unfold cutIsFull
  rw [mark_subtype_image_univ]
  exact ⟨Subset.rfl,rfl⟩

noncomputable def receiverSubdivision (M : Matroid E) (hm : CircuitConnected M)
    (H : Set E) (hH : H⊂M.E) (hn : ∀ i∈H,M.IsNonloop i) (hHne : H.Nonempty) :
    MarkSubdivision (M.comap (Subtype.val : H→E)) (cutIsFull M (M.E\H) H)
      (receiverCut_full_ground M (M.E\H) H) := by
  let N := M.comap (Subtype.val : H→E)
  have hg : N.E=univ := by rw [comap_ground_eq]; exact Set.eq_univ_of_forall (fun i=>hH.subset i.property)
  have hm' (i : H) : N.IsNonloop i := by
    change (M.comap Subtype.val).IsNonloop i
    rw [←indep_singleton,comap_indep_iff,image_singleton,indep_singleton]
    exact ⟨hn _ i.property,Subtype.val_injective.injOn⟩
  let : Nonempty H := hHne.to_subtype
  have pos : 0<zRank N univ := by
    let i : H := Classical.choice inferInstance
    have H' := zRank_mono N (subset_univ ({i} : Set H))
    have L : zRank N ({i} : Set H)=1 := by simp [zRank,(hm' i).eRk_eq]
    omega
  have size : 2≤Fintype.card (Option H) := by
    rw [Fintype.card_option]
    have H' : 0<Fintype.card H := Fintype.card_pos
    omega
  have hB : (M.E\H).Nonempty := by
    obtain ⟨i,hi,hn⟩ := Set.exists_of_ssubset hH
    exact ⟨i,hi,hn⟩
  have h0 := fullLoss_empty_not_of_connected M hm hB hHne disjoint_sdiff_right
    (by rw [union_comm,sdiff_union_of_subset hH.subset])
  apply buildMarkSubdivision N _ (cutIsFull_modular M (M.E\H) H) hg _ _ hm' pos size
  simpa only [cutIsFull,image_empty] using h0

theorem receiverSubdivision_sum_reserve (M : Matroid E) (hm : CircuitConnected M)
    (H : Set E) (hH : H⊂M.E) (hn : ∀ i∈H,M.IsNonloop i) (hHne : H.Nonempty) :
    let N := M.comap (Subtype.val : H→E)
    let C := cutIsFull M (M.E\H) H
    let hAll := receiverCut_full_ground M (M.E\H) H
    let _ := Fintype.ofFinite (ZeroCell N C hAll)
    intrinsicReserve (M ↾ H) =
      ∑ i : ZeroCell N C hAll, Cells.rankTop ((receiverSubdivision M hm H hH hn hHne).model i) := by
  intro N C hAll inst
  let : Fintype (ZeroCell N C hAll) := inst
  have K := (receiverSubdivision M hm H hH hn hHne).sum_weight
  have eq : intrinsicReserve (M ↾ H)=Cells.rankTop (freeMarked N) := by
    unfold intrinsicReserve
    change Cells.rankTop (freeMarked ((M ↾ H).comap (Subtype.val : H→E)))=_
    rw [comap_restrict_subtype_eq M H hH.subset]
  exact eq.trans K

#print axioms receiverSubdivision_sum_reserve
end KiwiLean.Speyer.Structure.Penultimate
