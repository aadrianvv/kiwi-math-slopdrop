module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverMultiplicity

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem senderReceiver_positive_term (M : Matroid E) {X : Set E} (hX : PositiveRayGroup M X)
    (q : TerminalIdx (M ／ X)) :
    let H := senderReceiverGround M X q
    (Cells.rankTop ((M ↾ H) ／ X)≠0) ∧
      AllPositiveComponents ((M.comap (Subtype.val : H→E)) ／ (Subtype.val ⁻¹' X)) := by
  intro H
  let Q := M ／ X
  let R := (M ↾ H) ／ X
  let S := M ／ H
  let W := Q.E \ terminalBlock Q q
  have K := senderReceiverGround_restrict_terminal M hX.2.1.subset q
  change FullLoss M (terminalBlock Q q) H X ∧ M ／ H=Q ↾ terminalBlock Q q ∧ R=Q ↾ W at K
  have eqR : R=Q ↾ W := K.2.2
  have hs : alwaysSaturated Q W :=
    alwaysSaturated_compl Q (terminalBlock_alwaysSaturated Q q)
  have hp : AllPositiveComponents R := by
    rw [eqR]
    exact (terminalBlock_restrict_exterior_iff Q hs).mpr (fun i _=>hX.2.2.2.2.2 i)
  have h := senderReceiver_fullLoss' M hX.2.1.subset q
  have hH := senderReceiver_good M hX q
  have e := fullLoss_balanced_factor_zRank M h disjoint_sdiff_right
    (by rw [union_comm,sdiff_union_of_subset hH.2.1.subset])
  dsimp only at e
  have d : Disjoint R.E S.E := by rw [contract_ground,restrict_ground_eq,contract_ground]
                                  exact disjoint_sdiff_right.mono_left sdiff_subset
  change Q=R.disjointSum S d at e
  have r := clean_of_rankTop_nonzero' Q hX.2.2.2.2.1
  have wt : Cells.rankTop Q=Cells.rankTop R*Cells.rankTop S := by
    conv_lhs => rw [e]
    exact rankTop_disjointSum_clean_allow_empty R S d (e ▸ r)
  exact ⟨(mul_ne_zero_iff.mp (wt ▸ hX.2.2.2.2.1)).1,
    (allPositiveComponents_local_contraction M h.1 hH.2.1.subset).mpr hp⟩

#print axioms senderReceiver_positive_term
end KiwiLean.Speyer.Structure.Penultimate
