module

public import KiwiLean.SpeyerP2bcSupport.P2bPackedDeficitBracket

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem retained_component_block (M : Matroid E) (s : Finset (TerminalIdx M))
    (q : TerminalIdx (M ↾ terminalPart M s)) :
    terminalBlock (M ↾ terminalPart M s) q =
      terminalBlock M (terminalPart_componentEquiv M s q).val := by
  let L := M ↾ terminalPart M s
  induction q using Quotient.inductionOn
  rename_i a
  change terminalBlock L (Quotient.mk (circuitSetoid L) a) =
    terminalBlock M (Quotient.mk (circuitSetoid M) ⟨a.val,terminalPart_ground M s a.property⟩)
  ext x
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨terminalPart_ground M s hx,Quotient.sound ?_⟩
    rcases Quotient.exact h with e|⟨C,hC,hxC,haC⟩
    · exact Or.inl (Subtype.ext (congrArg (fun y : L.E=>y.val) e))
    · exact Or.inr ⟨C,((restrict_isCircuit_iff (terminalPart_ground M s)).mp hC).1,hxC,haC⟩
  · rintro ⟨hx,h⟩
    rcases Quotient.exact h with e|⟨C,hC,hxC,haC⟩
    · have eq : x=a.val := congrArg (fun y : M.E=>y.val) e
      exact ⟨eq.symm ▸ a.property,Quotient.sound (Or.inl (Subtype.ext eq))⟩
    · have K : C⊆terminalPart M s := terminalPart_circuit_inside M hC haC a.property
      exact ⟨K hxC,Quotient.sound (Or.inr ⟨C,
        (restrict_isCircuit_iff (terminalPart_ground M s)).mpr ⟨hC,K⟩,hxC,haC⟩)⟩

theorem positiveTerminal_restrict_all (M : Matroid E) :
    let s := positiveTerminal M
    let L := M ↾ terminalPart M s
    ∀ q : TerminalIdx L,0 < zCard (terminalBlock L q)-2*zRank L (terminalBlock L q) := by
  intro s L q
  have membership : (terminalPart_componentEquiv M s q).val∈s :=
    (terminalPart_componentEquiv M s q).property
  have H := (positiveTerminal_mem M _).mp membership
  have e := retained_component_block M s q
  have Z : zRank L (terminalBlock L q)=zRank M (terminalBlock L q) := by
    change zRank (M ↾ terminalPart M s) (terminalBlock L q) = _
    have h : terminalBlock L q⊆terminalPart M s := fun i hi=>hi.choose
    simp only [zRank,M.restrict_eRk_eq h]
  rwa [Z,e]

#print axioms positiveTerminal_restrict_all
end KiwiLean.Speyer.Structure.Cells
