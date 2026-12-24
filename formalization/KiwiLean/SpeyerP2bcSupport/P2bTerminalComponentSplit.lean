module

public import KiwiLean.SpeyerP2bcSupport.P2bTerminalComponentCount
public import KiwiLean.SpeyerP2bcSupport.P2bFullLossGroupSplit

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem terminalBlock_side_of_rankSplit (M : Matroid E) {A B : Set E}
    (h : RankSplit (zRank M) M.E A B) (i : TerminalIdx M) :
    terminalBlock M i⊆A ∨ terminalBlock M i⊆B := by
  obtain ⟨x,hx⟩ := terminalBlock_nonempty M i
  have xAB : x∈A∪B := h.2.2.2.1.symm ▸ hx.choose
  have H (y : E) (hy : y∈terminalBlock M i) :
      y=x ∨ ∃ C,M.IsCircuit C ∧ y∈C ∧ x∈C := by
    obtain ⟨xg,xq⟩ := hx
    obtain ⟨yg,yq⟩ := hy
    rcases Quotient.exact (yq.trans xq.symm) with e|e
    · exact Or.inl (congrArg Subtype.val e)
    · exact Or.inr e
  rcases xAB with xa|xb
  · left
    intro y hy
    rcases H y hy with rfl|⟨C,hC,hyC,hxC⟩
    · exact xa
    · rcases rankSplit_no_crossing_circuit h hC with hA|hB
      · exact hA hyC
      · exact (Set.disjoint_left.mp h.2.2.1 xa (hB hxC)).elim
  · right
    intro y hy
    rcases H y hy with rfl|⟨C,hC,hyC,hxC⟩
    · exact xb
    · rcases rankSplit_no_crossing_circuit h hC with hA|hB
      · exact (Set.disjoint_left.mp h.2.2.1 (hA hxC) xb).elim
      · exact hB hyC

theorem terminalPart_rankSplit_left (M : Matroid E) {A B : Set E}
    (h : RankSplit (zRank M) M.E A B) :
    let _ := Fintype.ofFinite (TerminalIdx M)
    terminalPart M (Finset.univ.filter (fun i=>terminalBlock M i⊆A))=A := by
  classical
  intro inst
  ext x
  simp only [terminalPart,mem_iUnion,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,hx⟩
    exact hi hx
  · intro hx
    have H : A⊆M.E := h.2.2.2.1 ▸ subset_union_left
    let i := Quotient.mk (circuitSetoid M) ⟨x,H hx⟩
    have xi : x∈terminalBlock M i := ⟨H hx,rfl⟩
    refine ⟨i,?_,xi⟩
    exact (terminalBlock_side_of_rankSplit M h i).resolve_right (fun hs=>Set.disjoint_left.mp h.2.2.1 hx (hs xi))

theorem terminalPart_rankSplit_component_count (M : Matroid E) {A B : Set E}
    (h : RankSplit (zRank M) M.E A B) :
    circuitComponentCount M=circuitComponentCount (M ↾ A)+circuitComponentCount (M ↾ B) := by
  classical
  let : Fintype (TerminalIdx M) := Fintype.ofFinite _
  let a := Finset.univ.filter (fun i=>terminalBlock M i⊆A)
  let b := Finset.univ.filter (fun i=>terminalBlock M i⊆B)
  have EA : terminalPart M a=A := terminalPart_rankSplit_left M h
  have hs : RankSplit (zRank M) M.E B A :=
    ⟨h.2.1,h.1,h.2.2.1.symm,(union_comm _ _).trans h.2.2.2.1,
      (add_comm _ _).trans h.2.2.2.2⟩
  have EB : terminalPart M b=B := terminalPart_rankSplit_left M hs
  have hab : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,hx⟩ := terminalBlock_nonempty M i
    exact Set.disjoint_left.mp h.2.2.1 ((Finset.mem_filter.mp hi).2 hx) ((Finset.mem_filter.mp hj).2 hx)
  have all : a∪b=Finset.univ := by
    ext i
    simpa [a,b] using terminalBlock_side_of_rankSplit M h i
  rw [←EA,←EB,terminalPart_component_count,terminalPart_component_count,←Finset.card_union_of_disjoint hab,
    all,Finset.card_univ,circuitComponentCount,Nat.card_eq_fintype_card]

theorem signedRankTop_rankSplit (M : Matroid E) {A B : Set E}
    (h : RankSplit (zRank M) M.E A B) (hc : cleanGround M) :
    signedRankTop M=signedRankTop (M ↾ A)*signedRankTop (M ↾ B) := by
  rw [signedRankTop,signedRankTop,signedRankTop,terminalPart_rankSplit_component_count M h,
    rankTop_mul_on_rankSplit M h hc,pow_add]
  ring

#print axioms signedRankTop_rankSplit
end KiwiLean.Speyer.Structure.Cells
