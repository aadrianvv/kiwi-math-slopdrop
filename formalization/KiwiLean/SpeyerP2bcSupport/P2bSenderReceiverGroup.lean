module

public import KiwiLean.SpeyerP2bcSupport.P2bGlobalPositiveGroup

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

noncomputable def senderReceiverGround (M : Matroid E) (L : Set E) (q : TerminalIdx (M ／ L)) : Set E :=
  M.E\terminalBlock (M ／ L) q

theorem senderReceiverGround_restrict_terminal (M : Matroid E) {L : Set E}
    (hL : L⊆M.E) (q : TerminalIdx (M ／ L)) :
    let H := senderReceiverGround M L q
    let B := terminalBlock (M ／ L) q
    FullLoss M B H L ∧ M ／ H=(M ／ L) ↾ B ∧ (M ↾ H) ／ L=(M ／ L) ↾ ((M ／ L).E\B) := by
  intro H B
  have E' : terminalPart (M ／ L) {q}=B := by
    ext x; simp [terminalPart,B]
  have K := fullLoss_of_terminal_complement M hL {q}
  dsimp only at K
  rw [E'] at K
  exact K

theorem senderReceiver_contraction_positive (M : Matroid E) {L : Set E}
    (hL : PositiveRayGroup M L) (q : TerminalIdx (M ／ L)) :
    let H := senderReceiverGround M L q
    H.Nonempty ∧ H⊂M.E ∧ M.IsFlat H ∧ CircuitConnected (M ／ H) ∧
       rankTop (M ／ H) ≠ 0 ∧ rankDeficit (M ／ H) (M ／ H).E < 0 := by
  intro H
  let B := terminalBlock (M ／ L) q
  let Q := M ／ L
  have hB : B.Nonempty := terminalBlock_nonempty Q q
  have g : Q.E=M.E\L := contract_ground _ _
  have ge : B⊆Q.E := fun i hi=>hi.choose
  have gB : B⊆M.E := ge.trans sdiff_subset
  have Qp : rankTop Q≠0 := hL.2.2.2.2.1
  have Qc : cleanGround Q := by
    by_contra hn
    exact Qp (by simp [rankTop,actualG,(hB.mono ge).ne_empty,hn])
  obtain ⟨hl,hr,_⟩ := senderReceiverGround_restrict_terminal M hL.2.1.subset q
  change FullLoss M B H L at hl
  change M ／ H=Q ↾ B at hr
  have hN : H.Nonempty := hL.1.mono hl.1
  have hHp : H⊂M.E := by
    exact sdiff_subset.ssubset_of_ne (by
      intro h; obtain ⟨x,hx⟩ := hB
      have K : x∈H := by rw [show H=M.E from h]; exact gB hx
      exact K.2 hx)
  have hc : cleanGround (M ／ H) := by
    rw [hr]
    have K : terminalPart Q {q}=B := by
      change terminalPart Q {q}=terminalBlock Q q
      ext x; simp [terminalPart]
    exact K ▸ clean_terminalPart Q Qc {q}
  have conn : CircuitConnected (M ／ H) := by
    rw [hr]
    exact component_restrict_connected Q q
  have hp : rankTop (M ／ H)≠0 := hr.symm ▸ terminal_component_top_nonzero Q Qc Qp q
  have he : rankDeficit (M ／ H) (M ／ H).E < 0 := by
    rw [hr,restrict_ground_eq]
    have K := hL.2.2.2.2.2 q
    change 0<zCard B-2*zRank Q B at K
    have r : zRank (Q ↾ B) B=zRank Q B := by simp only [zRank,Q.restrict_eRk_eq Subset.rfl]
    rw [rankDeficit,r]
    omega
  exact ⟨hN,hHp,flat_of_contract_nonloops M hHp.subset (fun i hi=>(hc i hi).1),conn,hp,he⟩

#print axioms senderReceiver_contraction_positive
end KiwiLean.Speyer.Structure.Cells
