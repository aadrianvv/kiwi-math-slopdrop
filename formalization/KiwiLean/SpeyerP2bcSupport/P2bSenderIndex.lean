module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverLiftWeight
public import KiwiLean.SpeyerP2bcSupport.P2bSenderOccupationExact

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

def ReceiverGroundGood (M : Matroid E) (H : Set E) : Prop :=
  H.Nonempty ∧ H⊂M.E ∧ M.IsFlat H ∧ CircuitConnected (M ／ H) ∧
  Cells.rankTop (M ／ H)≠0 ∧ rankDeficit (M ／ H) (M ／ H).E<0

theorem senderReceiver_good (M : Matroid E) {L : Set E} (hL : PositiveRayGroup M L)
    (q : TerminalIdx (M ／ L)) : ReceiverGroundGood M (senderReceiverGround M L q) :=
  senderReceiver_contraction_positive M hL q

theorem senderReceiver_fullLoss' (M : Matroid E) {L : Set E}
    (hL : L⊆M.E) (q : TerminalIdx (M ／ L)) :
    let H := senderReceiverGround M L q
    FullLoss M (M.E \ H) H L := by
  intro H
  have K := (senderReceiverGround_restrict_terminal M hL q).1
  have e : M.E \ H=terminalBlock (M ／ L) q := by
    change M.E\(M.E\terminalBlock (M ／ L) q)=_
    exact sdiff_sdiff_cancel_left (fun i hi=>hi.choose.1)
  exact e.symm ▸ K

theorem senderReceiver_terminal_clean (M : Matroid E) {L : Set E} (hL : PositiveRayGroup M L)
    (q : TerminalIdx (M ／ L)) :
    cleanGround ((M ↾ senderReceiverGround M L q) ／ L) := by
  let Q := M ／ L
  have n : Q.E.Nonempty := (terminalBlock_nonempty Q q).mono fun _ hi=>hi.choose
  have c : cleanGround Q := by
    by_contra hn
    have hz : Cells.rankTop Q=0 := by simp [Cells.rankTop,actualG,n.ne_empty,hn]
    exact hL.2.2.2.2.1 hz
  let : Fintype (TerminalIdx Q) := Fintype.ofFinite _
  have e : Q.E\terminalBlock Q q=terminalPart Q (Finset.univ.erase q) := by
    ext x; constructor
    · rintro ⟨hx,h⟩
      let i : TerminalIdx Q := Quotient.mk _ ⟨x,hx⟩
      have xi : x∈terminalBlock Q i := ⟨hx,rfl⟩
      have n : i≠q := fun e=>h (e ▸ xi)
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨n,Finset.mem_univ _⟩,xi⟩⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨hi',hx⟩ := mem_iUnion.mp hi
      refine ⟨hx.choose,fun hq=>?_⟩
      exact (Finset.mem_erase.mp hi').1 (hx.choose_spec.symm.trans (by
        obtain ⟨g,e⟩ := hq
        have k : (⟨x,hx.choose⟩ : Q.E)=⟨x,g⟩ := Subtype.ext rfl
        exact (congrArg (Quotient.mk (circuitSetoid Q)) k).trans e))
  rw [(senderReceiverGround_restrict_terminal M hL.2.1.subset q).2.2,e]
  exact clean_terminalPart Q c _

theorem positiveGroup_sum_expand (M : Matroid E) {I J L : Set E} (hi : M.IsBase I)
    (hj : M.IsBase J) (hd : Disjoint I J) (hL : PositiveRayGroup M L)
    (A : TerminalIdx (M ／ L)→ℝ) (hA : ∀ q,A q=intrinsicReserve (M ↾ L)) :
    let _ := Fintype.ofFinite (TerminalIdx (M ／ L))
    intrinsicReserve (M ↾ L)*(-signedRankTop (M ／ L))*
        tightReceiverWeight M (M.E\L) L (M.E\(I∪J)) =
      ∑ q, A q*(-signedRankTop (M ／ L))*senderAllocation M I J L q := by
  intro inst
  let : Fintype (TerminalIdx (M ／ L)) := inst
  simp only [hA,←Finset.mul_sum,senderAllocation_sum M hi hj hd hL]

#print axioms senderReceiver_fullLoss'
#print axioms senderReceiver_terminal_clean
#print axioms positiveGroup_sum_expand
end KiwiLean.Speyer.Structure.Penultimate
