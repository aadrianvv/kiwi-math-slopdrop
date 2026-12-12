module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverBackGroup

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem receiverMarkedAppendable_clean_contraction (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (ng : N.E=univ) (hAll : C (univ : Set E))
    (D : MarkSubdivision N C hAll) (j : ZeroCell N C hAll) (F : {G : Set E // C G})
    (happ : receiverMarkedAppendable N C cut hAll D j F) :
    cleanGround (N ／ F.val) := by
  let Q := D.model j
  let X := Q ↾ markedOldSet F.val
  let R := (capMarkMatroid N C cut) ／ markedOldSet F.val
  have d : Disjoint X.E R.E := by rw [restrict_ground_eq,contract_ground]
                                  exact disjoint_sdiff_right
  have eq : Q=X.disjointSum R d := receiverMarkedAppendable_split N C cut hAll D j F happ
  have h : cleanGround (R.disjointSum X d.symm) := by
    rw [←(disjointSum_comm (M:=X) (N:=R) (h:=d)),←eq]
    exact D.clean j
  have hR := clean_disjointSum_factor_left R X d.symm h
  have e : R=(N ／ F.val).mapEmbedding (oldEmbed : E ↪ Option E) :=
    marked_contract_eq_oldMap N C cut ng F.property
  have hf : R.E⊆range (oldEmbed : E ↪ Option E) := by
    rw [e]
    exact image_subset_range _ _
  have K := clean_comap_of_ground_subset_range R oldEmbed hf hR
  rw [e] at K
  exact (show ((N ／ F.val).mapEmbedding oldEmbed).comap oldEmbed=N ／ F.val from comap_map oldEmbed.injective) ▸ K

theorem receiverBack_positive_group (M : Matroid E) (hm : CircuitConnected M)
    {H : Set E} (D : ReceiverData M H) (j : D.Cell)
    (hwt : Cells.rankTop ((D.model hm).model j)≠0)
    (F : {G : Set H // D.C G})
    (happ : receiverMarkedAppendable D.N D.C D.cut D.all (D.model hm) j F)
    (hpos : AllPositiveComponents (D.N ／ F.val)) :
    let X : Set E := Subtype.val '' F.val
    PositiveRayGroup M X := by
  intro X
  have hX : FullLoss M (M.E \ H) H X := F.property
  have hFn : F.val.Nonempty := by
    by_contra hn
    have e : F.val=∅ := not_nonempty_iff_eq_empty.mp hn
    exact D.nonemptyCut hm (e ▸ F.property)
  have hn := hFn.image (Subtype.val : H→E)
  have eF : Subtype.val ⁻¹' X=F.val := preimage_image_eq _ Subtype.val_injective
  have hc := receiverMarkedAppendable_clean_contraction D.N D.C D.cut D.ground D.all (D.model hm) j F happ
  obtain ⟨i,hi,_⟩ := sender_recovers_from_appendable D.N D.C D.cut D.ground D.all
    (D.model hm) F hFn (D.nonemptyCut hm) D.nonloop j happ
  let P := senderLocalSubdivision D.N D.C D.cut D.ground D.nonloop F.property hFn (D.nonemptyCut hm)
  change (D.model hm).model j=senderLiftMatroid D.N (P.model i) (P.ground i) D.ground at hi
  have wt := sender_lift_weight D.N D.ground (P.model i) (P.ground i) (P.clean i) hc
    (hi ▸ (D.model hm).clean j)
  rw [←hi] at wt
  have nz := mul_ne_zero_iff.mp (wt ▸ hwt)
  have wp := markSubdivision_nonzero_ambient P i nz.1
  have eqp := sender_local_freeMarked_eq_reserve M hX.1 D.good.2.1.subset hn (fun i hi=>D.hn i (hX.1 hi))
  dsimp only at eqp
  have H' : Cells.rankTop (freeMarked (D.N.comap (Subtype.val : F.val→H)))=intrinsicReserve (M ↾ X) := by
    have K (Y Z : Set H) (e : Y=Z) :
        Cells.rankTop (freeMarked (D.N.comap (Subtype.val : Y→H))) =
          Cells.rankTop (freeMarked (D.N.comap (Subtype.val : Z→H))) := by subst Z; rfl
    exact (K _ _ eF.symm).trans eqp
  have hR := clean_of_rankTop_nonzero' (D.N ／ F.val) nz.2
  have chart := receiver_subtype_contraction_eq_comap M hX.1 D.good.2.1.subset
  change D.N ／ (Subtype.val ⁻¹' X)=_ at chart
  rw [eF] at chart
  have cover : ((M ↾ H) ／ X).E⊆range (Subtype.val : H→E) := by
    rw [contract_ground,restrict_ground_eq,Subtype.range_coe]
    exact sdiff_subset
  let f : H ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  have hC : cleanGround (((M ↾ H) ／ X).comap f) := chart ▸ hR
  have hw := rankTop_mapEmbedding_all_clean _ f hC
  rw [show ((((M ↾ H) ／ X).comap f).mapEmbedding f)=((M ↾ H) ／ X) from map_comap cover f.injective.injOn] at hw
  change _=Cells.rankTop (((M ↾ H) ／ X).comap (Subtype.val : H→E)) at hw
  rw [←chart] at hw
  have ap := allPositiveComponents_local_contraction M hX.1 D.good.2.1.subset
  change AllPositiveComponents (D.N ／ (Subtype.val ⁻¹' X)) ↔ _ at ap
  rw [eF] at ap
  exact fullLoss_positiveRayGroup_of_factors M D.good hX hn (H' ▸ wp) (ap.mp hpos) (hw.symm ▸ nz.2)

#print axioms receiverBack_positive_group
end KiwiLean.Speyer.Structure.Penultimate
