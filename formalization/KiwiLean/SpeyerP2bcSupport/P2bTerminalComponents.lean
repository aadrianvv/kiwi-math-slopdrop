module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverBackInterior
public import KiwiLean.SpeyerP2bcSupport.P2bCrowdComponents

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

abbrev TerminalIdx (M : Matroid E) := Quotient (circuitSetoid M)

def terminalBlock (M : Matroid E) (q : TerminalIdx M) : Set E :=
  {x | ∃ h : x∈M.E, Quotient.mk (circuitSetoid M) ⟨x,h⟩=q}

theorem terminalBlock_nonempty (M : Matroid E) (q : TerminalIdx M) :
    (terminalBlock M q).Nonempty := by
  induction q using Quotient.inductionOn
  rename_i i
  exact ⟨i.val,i.property,rfl⟩

theorem terminalBlock_circuit_inside (M : Matroid E) {Z : Set E} (hZ : M.IsCircuit Z)
    {q : TerminalIdx M} {x : E} (hx : x∈Z) (h : x∈terminalBlock M q) :
    Z⊆terminalBlock M q := by
  intro i hi
  refine ⟨hZ.subset_ground hi,?_⟩
  obtain ⟨hx',he⟩ := h
  exact (Quotient.sound (Or.inr ⟨Z,hZ,hi,hx⟩)).trans he

theorem terminalBlock_disjoint (M : Matroid E) {i j : TerminalIdx M} (h : i≠j) :
    Disjoint (terminalBlock M i) (terminalBlock M j) := by
  rw [Set.disjoint_left]
  rintro x ⟨hx,ex⟩ ⟨hy,ey⟩
  exact h (ex.symm.trans ey)

noncomputable def terminalPart (M : Matroid E) (t : Finset (TerminalIdx M)) : Set E :=
  ⋃ i∈t, terminalBlock M i

theorem terminalPart_ground (M : Matroid E) (s : Finset (TerminalIdx M)) :
    terminalPart M s⊆M.E := by
  intro x hx
  obtain ⟨i,h⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hi,h'⟩ := Set.mem_iUnion.mp h
  exact h'.choose

theorem terminalPart_nonempty (M : Matroid E) {s : Finset (TerminalIdx M)} (h : s.Nonempty) :
    (terminalPart M s).Nonempty := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨x,hx⟩ := terminalBlock_nonempty M i
  exact ⟨x,Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hx⟩⟩⟩

theorem terminalPart_circuit_inside (M : Matroid E) {s : Finset (TerminalIdx M)} {Z : Set E}
    (hZ : M.IsCircuit Z) {x : E} (hx : x∈Z) (h : x∈terminalPart M s) : Z⊆terminalPart M s := by
  obtain ⟨i,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨hi,hxi⟩ := Set.mem_iUnion.mp h
  exact (terminalBlock_circuit_inside M hZ hx hxi).trans
    (fun z hz=>Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hz⟩⟩)

theorem clean_terminalPart (M : Matroid E) (hc : cleanGround M)
    (s : Finset (TerminalIdx M)) : cleanGround (M ↾ terminalPart M s) := by
  intro i hi
  have H := hc i (terminalPart_ground M s hi)
  refine ⟨restrict_isNonloop_iff.mpr ⟨H.1,hi⟩,fun h=>H.2 ?_⟩
  apply (isColoop_iff_forall_notMem_isCircuit (terminalPart_ground M s hi)).mpr
  intro Z hZ hiZ
  have hz : Z⊆terminalPart M s := terminalPart_circuit_inside M hZ hiZ hi
  exact h.notMem_isCircuit ((restrict_isCircuit_iff (terminalPart_ground M s)).mpr ⟨hZ,hz⟩) hiZ

theorem terminalPart_insert (M : Matroid E) (q : TerminalIdx M) (s : Finset (TerminalIdx M)) :
    terminalPart M (insert q s)=terminalBlock M q∪terminalPart M s := by
  ext i; simp [terminalPart,mem_iUnion,Finset.mem_insert]

theorem terminalPart_disjoint_insert (M : Matroid E) (q : TerminalIdx M)
    (s : Finset (TerminalIdx M)) (h : q∉s) : Disjoint (terminalBlock M q) (terminalPart M s) := by
  rw [Set.disjoint_left]
  intro i hq hs
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hs
  obtain ⟨hm,hj⟩ := Set.mem_iUnion.mp hj
  have ne : q≠j := fun e=>h (e.symm ▸ hm)
  exact Set.disjoint_left.mp (terminalBlock_disjoint M ne) hq hj

theorem rankTop_terminalPart_product (M : Matroid E) (hc : cleanGround M)
    (s : Finset (TerminalIdx M)) :
    rankTop (M ↾ terminalPart M s)=∏ j∈s,rankTop (M ↾ terminalBlock M j) := by
  induction s using Finset.induction_on with
  | empty =>
    have H : terminalPart M ∅=∅ := by ext x; simp [terminalPart]
    rw [H]
    simp [rankTop,actualG,eRank_def]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    by_cases hn : s.Nonempty
    · let A := terminalBlock M j
      let B := terminalPart M s
      let Q := M ↾ terminalPart M (insert j s)
      have qe : A∪B=Q.E := (terminalPart_insert M j s).symm
      have rs : RankSplit (zRank Q) Q.E A B := by
        apply rankSplit_of_no_crossing_circuit (terminalBlock_nonempty M j) (terminalPart_nonempty M hn)
          (terminalPart_disjoint_insert M j s hj) qe
        intro Z hZ
        have hI := ((restrict_isCircuit_iff (terminalPart_ground M _)).mp hZ).1
        obtain ⟨x,hx⟩ := hI.nonempty
        rcases qe.symm ▸ hZ.subset_ground hx with h|h
        · exact Or.inl (terminalBlock_circuit_inside M hI hx h)
        · exact Or.inr (terminalPart_circuit_inside M hI hx h)
      have hA : A⊆Q.E := qe ▸ subset_union_left
      have hB : B⊆Q.E := qe ▸ subset_union_right
      have l : Q ↾ A=M ↾ A := restrict_restrict_eq M hA
      have r : Q ↾ B=M ↾ B := restrict_restrict_eq M hB
      change rankTop Q = _
      rw [rankTop_mul_on_rankSplit Q rs (clean_terminalPart M hc _),l,r,ih]
    · have h0 := Finset.not_nonempty_iff_eq_empty.mp hn
      subst s
      simp [terminalPart]

#print axioms rankTop_terminalPart_product
end KiwiLean.Speyer.Structure.Cells
