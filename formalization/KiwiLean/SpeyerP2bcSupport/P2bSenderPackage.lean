module

public import KiwiLean.SpeyerP2bcSupport.P2bSenderIndex
public import KiwiLean.SpeyerP2bcSupport.P2bReceiverMarkedBijection

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

structure ReceiverData (M : Matroid E) (H : Set E) where
  good : ReceiverGroundGood M H
  hn : ∀ i∈H,M.IsNonloop i

namespace ReceiverData

abbrev N {M : Matroid E} {H : Set E} (_ : ReceiverData M H) :=
  M.comap (Subtype.val : H→E)
abbrev C {M : Matroid E} {H : Set E} (_ : ReceiverData M H) :=
  cutIsFull M (M.E \ H) H
abbrev all {M : Matroid E} {H : Set E} (D : ReceiverData M H) :
    D.C (univ : Set H) := receiverCut_full_ground M (M.E \ H) H
abbrev cut {M : Matroid E} {H : Set E} (D : ReceiverData M H) :
    ModularCutAxioms (zRank D.N) D.C := cutIsFull_modular M (M.E \ H) H
abbrev Cell {M : Matroid E} {H : Set E} (D : ReceiverData M H) := ZeroCell D.N D.C D.all
noncomputable def model {M : Matroid E} {H : Set E} (D : ReceiverData M H)
    (hm : CircuitConnected M) : MarkSubdivision D.N D.C D.all :=
  receiverSubdivision M hm H D.good.2.1 D.hn D.good.1
theorem ground {M : Matroid E} {H : Set E} (D : ReceiverData M H) : D.N.E=univ := by
  rw [comap_ground_eq]
  exact Set.eq_univ_of_forall (fun i=>D.good.2.1.subset i.property)
theorem nonloop {M : Matroid E} {H : Set E} (D : ReceiverData M H) (i : H) :
    D.N.IsNonloop i := by
  change (M.comap Subtype.val).IsNonloop i
  rw [←indep_singleton,comap_indep_iff,image_singleton,indep_singleton]
  exact ⟨D.hn _ i.property,Subtype.val_injective.injOn⟩
theorem nonemptyCut {M : Matroid E} {H : Set E} (D : ReceiverData M H) (hm : CircuitConnected M) :
    ¬D.C ∅ := by
  have B : (M.E \ H).Nonempty := by
    obtain ⟨x,hx,hx'⟩ := Set.exists_of_ssubset D.good.2.1
    exact ⟨x,hx,hx'⟩
  have K := fullLoss_empty_not_of_connected M hm B D.good.1 disjoint_sdiff_right
    (by rw [union_comm,sdiff_union_of_subset D.good.2.1.subset])
  simpa only [C,cutIsFull,image_empty] using K

end ReceiverData

theorem senderReceiverData (M : Matroid E) (hn : ∀ i∈M.E,M.IsNonloop i) {L : Set E}
    (hL : PositiveRayGroup M L) (q : TerminalIdx (M ／ L)) :
    ReceiverData M (senderReceiverGround M L q) :=
  ⟨senderReceiver_good M hL q,fun i hi=>hn i hi.1⟩

omit [Fintype E] in
theorem senderReceiver_cut_mem (M : Matroid E) {L H : Set E} (h : FullLoss M (M.E \ H) H L) :
    cutIsFull M (M.E \ H) H (Subtype.val ⁻¹' L) := by
  unfold cutIsFull
  rw [image_preimage_eq_of_subset (by simpa using h.1)]
  exact h

omit [Fintype E] in
theorem senderReceiver_cut_nonempty {M : Matroid E} {L H : Set E}
    (h : FullLoss M (M.E \ H) H L) (hne : L.Nonempty) :
    (Subtype.val ⁻¹' L : Set H).Nonempty := by
  obtain ⟨x,hx⟩ := hne
  exact ⟨⟨x,h.1 hx⟩,hx⟩

noncomputable def senderPackage (M : Matroid E) (hm : CircuitConnected M) (hn : ∀ i∈M.E,M.IsNonloop i)
    {L : Set E} (hL : PositiveRayGroup M L) (q : TerminalIdx (M ／ L)) :=
  let D := senderReceiverData M hn hL q
  let h := senderReceiver_fullLoss' M hL.2.1.subset q
  senderLocalSubdivision D.N D.C D.cut D.ground D.nonloop
    (senderReceiver_cut_mem M h) (senderReceiver_cut_nonempty h hL.1) (D.nonemptyCut hm)

theorem senderPackage_sum (M : Matroid E) (hm : CircuitConnected M) (hn : ∀ i∈M.E,M.IsNonloop i)
    {L : Set E} (hL : PositiveRayGroup M L) (q : TerminalIdx (M ／ L)) :
    let H := senderReceiverGround M L q
    let D := senderReceiverData M hn hL q
    let F : Set H := Subtype.val ⁻¹' L
    let hFull := senderCut_full_ground D.N (senderReceiver_cut_mem M (senderReceiver_fullLoss' M hL.2.1.subset q))
    let Z := ZeroCell (D.N.comap (Subtype.val : F→H)) (fun X=>D.C (Subtype.val '' X)) hFull
    let _ := Fintype.ofFinite Z
    (∑ i : Z,Cells.rankTop ((senderPackage M hm hn hL q).model i))=intrinsicReserve (M ↾ L) := by
  intro H D F hf Z inst
  let : Fintype Z := inst
  have h := senderReceiver_fullLoss' M hL.2.1.subset q
  exact (senderPackage M hm hn hL q).sum_weight.symm.trans
    (sender_local_freeMarked_eq_reserve M h.1 D.good.2.1.subset hL.1
      (fun i hi=>hn i (hL.2.1.subset hi)))

theorem senderPackage_forward (M : Matroid E) (hm : CircuitConnected M) (hn : ∀ i∈M.E,M.IsNonloop i)
    {L : Set E} (hL : PositiveRayGroup M L) (q : TerminalIdx (M ／ L)) :
    let H := senderReceiverGround M L q
    let D := senderReceiverData M hn hL q
    let F : Set H := Subtype.val ⁻¹' L
    let hFull := senderReceiver_cut_mem M (senderReceiver_fullLoss' M hL.2.1.subset q)
    let hF : D.C F := hFull
    let F' : {G : Set H // D.C G} := ⟨F,hF⟩
    let N' := D.N.comap (Subtype.val : F→H)
    let C' (X : Set F) := D.C (Subtype.val '' X)
    let hAll' := senderCut_full_ground D.N hF
    let P := senderPackage M hm hn hL q
    ∀ i : ZeroCell N' C' hAll', ∃ j : D.Cell,
      receiverMarkedAppendable D.N D.C D.cut D.all (D.model hm) j F' ∧
      (D.model hm).model j = senderLiftMatroid D.N (P.model i) (P.ground i) D.ground ∧
      Cells.rankTop ((D.model hm).model j) =
        Cells.rankTop (P.model i)*Cells.rankTop ((M ↾ H) ／ L) := by
  intro H D F hf hF F' N' C' hAll' P i
  have H' := senderReceiver_fullLoss' M hL.2.1.subset q
  have hc := senderReceiver_terminal_clean M hL q
  have cover : ((M ↾ H) ／ L).E ⊆ range (Subtype.val : H→E) := by
    rw [contract_ground,restrict_ground_eq,Subtype.range_coe]
    exact sdiff_subset
  have hRc : cleanGround (D.N ／ F) := by
    change cleanGround ((M.comap (Subtype.val : H→E)) ／ (Subtype.val ⁻¹' L))
    rw [receiver_subtype_contraction_eq_comap M H'.1 D.good.2.1.subset]
    exact clean_comap_of_ground_subset_range _ ⟨Subtype.val,Subtype.val_injective⟩ cover hc
  have fn : F.Nonempty := senderReceiver_cut_nonempty H' hL.1
  have strict := sender_receiver_pure_strict M hm hL.1 D.good.2.1.subset H'
  obtain ⟨j,hj,_⟩ := sender_lift_into_receiver_package D.N D.C D.cut D.ground D.all
    (D.model hm) F' fn (D.nonemptyCut hm) D.nonloop hRc strict i
  refine ⟨j,appendable_of_actual_sender_image D.N D.C D.cut D.ground D.all (D.model hm)
    F' fn (D.nonemptyCut hm) D.nonloop i j hj,hj,?_⟩
  change (D.model hm).model j = senderLiftMatroid D.N (P.model i) (P.ground i) D.ground at hj
  have he := sender_lift_weight D.N D.ground (P.model i) (P.ground i) (P.clean i) hRc
    (hj ▸ (D.model hm).clean j)
  rw [←hj,sender_receiver_local_contraction_weight M H'.1 D.good.2.1.subset hc] at he
  exact he

#print axioms senderPackage_sum
#print axioms senderPackage_forward
end KiwiLean.Speyer.Structure.Penultimate
