module

public import KiwiLean.SpeyerP2bcSupport.P2bTerminalComponents
public import KiwiLean.SpeyerP2bcSupport.P2bTightTerminalSum

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem terminal_component_class_inPart (M : Matroid E) (s : Finset (TerminalIdx M))
    {x : E} (h : x∈terminalPart M s) :
    Quotient.mk (circuitSetoid M) ⟨x,terminalPart_ground M s h⟩∈s := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
  obtain ⟨hj,hj'⟩ := Set.mem_iUnion.mp hi
  obtain ⟨_,eq⟩ := hj'
  exact eq.symm ▸ hj

noncomputable def terminalPart_componentEquiv (M : Matroid E) (s : Finset (TerminalIdx M)) :
    TerminalIdx (M ↾ terminalPart M s) ≃ {i : TerminalIdx M // i∈s} := by
  let L := M ↾ terminalPart M s
  let a (i : L.E) : {j : TerminalIdx M // j∈s} :=
    ⟨Quotient.mk (circuitSetoid M) ⟨i.val,terminalPart_ground M s i.property⟩,
      terminal_component_class_inPart M s i.property⟩
  have E' (i j : L.E) : (circuitSetoid L).r i j ↔ a i=a j := by
    change (i=j ∨ ∃ C,L.IsCircuit C ∧ i.val∈C ∧ j.val∈C) ↔ _
    constructor
    · rintro (rfl|⟨C,hC,hi,hj⟩)
      · rfl
      · apply Subtype.ext
        exact Quotient.sound (Or.inr ⟨C,
          ((restrict_isCircuit_iff (terminalPart_ground M s)).mp hC).1,hi,hj⟩)
    · intro he
      have H := Quotient.exact (congrArg (fun z : {i : TerminalIdx M // i∈s}=>z.val) he)
      rcases H with h|⟨C,hC,hi,hj⟩
      · exact Or.inl (Subtype.ext (congrArg (fun z : M.E=>z.val) h))
      · have d : C⊆terminalPart M s := terminalPart_circuit_inside M hC hi i.property
        exact Or.inr ⟨C,(restrict_isCircuit_iff (terminalPart_ground M s)).mpr ⟨hC,d⟩,hi,hj⟩
  let b : TerminalIdx L→{j : TerminalIdx M // j∈s} := Quotient.lift a (fun i j h=>(E' i j).mp h)
  have binj : Function.Injective b := by
    intro i j e
    induction i using Quotient.inductionOn
    induction j using Quotient.inductionOn
    rename_i i j
    exact Quotient.sound ((E' i j).mpr e)
  have bsur : Function.Surjective b := by
    rintro ⟨q,hq⟩
    obtain ⟨x,hx⟩ := terminalBlock_nonempty M q
    have X : x∈L.E := Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨hq,hx⟩⟩
    refine ⟨Quotient.mk _ ⟨x,X⟩,Subtype.ext ?_⟩
    exact hx.choose_spec
  exact Equiv.ofBijective b ⟨binj,bsur⟩

theorem terminalPart_component_count (M : Matroid E) (s : Finset (TerminalIdx M)) :
    circuitComponentCount (M ↾ terminalPart M s)=s.card := by
  rw [circuitComponentCount,Nat.card_congr (terminalPart_componentEquiv M s)]
  exact Nat.card_eq_fintype_card.trans (Fintype.card_coe s)

theorem signedRankTop_terminalPart (M : Matroid E) (hc : cleanGround M)
    (s : Finset (TerminalIdx M)) :
    signedRankTop (M ↾ terminalPart M s)=
      (-1:ℝ)^(s.card)*∏ j∈s,rankTop (M ↾ terminalBlock M j) := by
  rw [signedRankTop,terminalPart_component_count,rankTop_terminalPart_product M hc]

#print axioms signedRankTop_terminalPart
end KiwiLean.Speyer.Structure.Cells
