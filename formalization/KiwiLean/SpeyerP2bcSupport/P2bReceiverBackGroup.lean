module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverBooleanExact

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem fullLoss_receiver_idx (M : Matroid E) {X H : Set E}
    (hH : ReceiverGroundGood M H) (hX : FullLoss M (M.E \ H) H X) :
    ∃! q : TerminalIdx (M ／ X),senderReceiverGround M X q=H := by
  let Q := M ／ X
  let L := (M ↾ H) ／ X
  let R := M ／ H
  let B := M.E \ H
  have e := fullLoss_balanced_factor_zRank M hX disjoint_sdiff_right
    (by rw [union_comm,sdiff_union_of_subset hH.2.1.subset])
  dsimp only at e
  have d : Disjoint L.E R.E := by rw [contract_ground,restrict_ground_eq,contract_ground]
                                  exact disjoint_sdiff_right.mono_left sdiff_subset
  change Q=L.disjointSum R d at e
  have g : R.E=B := contract_ground _ _
  have gQ : Q.E=L.E∪B := by rw [e,disjointSum_ground_eq,g]
  have sb : alwaysSaturated Q B := by
    have H := saturated_disjointSum_left_ground L R d
    rw [←e] at H
    have T := alwaysSaturated_compl Q H
    rw [gQ,union_comm,union_sdiff_cancel_right (Set.disjoint_iff_inter_eq_empty.mp (g ▸ d.symm)).subset] at T
    exact T
  have eqR : Q ↾ B=R := by rw [←g,e]; exact restrict_disjointSum_right_explicit L R d
  obtain ⟨x,hxe,hxh⟩ := Set.exists_of_ssubset hH.2.1
  let p : (Q ↾ B).E := ⟨x,hxe,hxh⟩
  let q : TerminalIdx Q := Quotient.mk _ ⟨x,sb.1 ⟨hxe,hxh⟩⟩
  have t := (terminalBlock_restrict_at Q sb (⟨x,hxe,hxh⟩ : B)).symm
  have rcon : CircuitConnected (Q ↾ B) := eqR.symm ▸ hH.2.2.2.1
  have tb : terminalBlock Q q=B := by
    rw [t,terminalBlock_eq_ground_of_connected _ rcon,restrict_ground_eq]
  have qb : senderReceiverGround M X q=H := by
    change M.E \ terminalBlock Q q=H
    rw [tb]
    exact sdiff_sdiff_cancel_left hH.2.1.subset
  refine ⟨q,qb,fun i hi=>?_⟩
  have ti : terminalBlock Q i=B := by
    change M.E \ terminalBlock Q i=H at hi
    change terminalBlock Q i=M.E \ H
    rw [←hi]
    exact (sdiff_sdiff_cancel_left (fun x hx=>hx.choose.1)).symm
  by_contra ht
  exact Set.disjoint_left.mp (terminalBlock_disjoint Q ht) (ti.symm ▸ (show x∈B from ⟨hxe,hxh⟩))
    (tb.symm ▸ (show x∈B from ⟨hxe,hxh⟩))

theorem allPositiveComponents_local_contraction (M : Matroid E) {X H : Set E}
    (hLH : X⊆H) (hH : H⊆M.E) :
    AllPositiveComponents ((M.comap (Subtype.val : H→E)) ／ (Subtype.val ⁻¹' X)) ↔
      AllPositiveComponents ((M ↾ H) ／ X) := by
  let R := (M ↾ H) ／ X
  let f : H ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  have hr : R.E⊆range f := by
    rw [contract_ground,restrict_ground_eq]
    change H \ X⊆range (Subtype.val : H→E)
    rw [Subtype.range_coe]
    exact sdiff_subset
  rw [receiver_subtype_contraction_eq_comap M hLH hH]
  have t := allPositiveComponents_mapEmbedding (R.comap f) f
  rw [show (R.comap f).mapEmbedding f=R from map_comap hr f.injective.injOn] at t
  exact t.symm

#print axioms fullLoss_receiver_idx
#print axioms allPositiveComponents_local_contraction
end KiwiLean.Speyer.Structure.Penultimate
