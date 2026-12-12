module

public import KiwiLean.SpeyerP2bcSupport.P2bSignedRayIntrinsic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem terminalPart_mem_iff (M : Matroid E) (s : Finset (TerminalIdx M)) (x : E) :
    x∈terminalPart M s ↔ ∃ hx : x∈M.E, Quotient.mk (circuitSetoid M) ⟨x,hx⟩∈s := by
  constructor
  · intro h
    exact ⟨terminalPart_ground M s h,terminal_component_class_inPart M s h⟩
  · rintro ⟨hx,h⟩
    exact Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨h,hx,rfl⟩⟩

theorem terminalPart_univ (M : Matroid E) :
    let _ := Fintype.ofFinite (TerminalIdx M)
    terminalPart M Finset.univ=M.E := by
  intro inst
  ext i
  rw [terminalPart_mem_iff]
  exact ⟨fun h=>h.choose,fun h=>⟨h,Finset.mem_univ _⟩⟩

theorem terminalPart_partition (M : Matroid E) (s : Finset (TerminalIdx M)) :
    let _ := Fintype.ofFinite (TerminalIdx M)
    terminalPart M (Finset.univ\s) = M.E\terminalPart M s := by
  intro inst
  ext x
  simp only [terminalPart_mem_iff,Finset.mem_sdiff,Finset.mem_univ,true_and,mem_sdiff]
  aesop

theorem terminalPart_noCross (M : Matroid E) (s : Finset (TerminalIdx M)) (C : Set E)
    (hC : M.IsCircuit C) :
    C⊆terminalPart M s ∨ C⊆M.E\terminalPart M s := by
  by_cases h : (C∩terminalPart M s).Nonempty
  · obtain ⟨x,hx,hxs⟩ := h
    exact Or.inl (terminalPart_circuit_inside M hC hx hxs)
  · exact Or.inr (fun x hx=>⟨hC.subset_ground hx,fun hs=>h ⟨x,hx,hs⟩⟩)

theorem terminalPart_rank_add (M : Matroid E) (s : Finset (TerminalIdx M)) :
    zRank M (terminalPart M s)+zRank M (M.E\terminalPart M s)=zRank M M.E := by
  by_cases h : (terminalPart M s).Nonempty ∧ (M.E\terminalPart M s).Nonempty
  · exact (rankSplit_of_no_crossing_circuit h.1 h.2 disjoint_sdiff_right
      (by rw [union_comm,sdiff_union_of_subset (terminalPart_ground M s)])
      (terminalPart_noCross M s)).2.2.2.2
  · rcases not_and_or.mp h with hl|hr
    · simp [Set.not_nonempty_iff_eq_empty.mp hl,zRank]
    · have eq : terminalPart M s=M.E :=
        (terminalPart_ground M s).antisymm (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hr))
      simp [eq,zRank]

noncomputable def positiveTerminal (M : Matroid E) : Finset (TerminalIdx M) :=
  Finset.univ.filter (fun i=>0 < zCard (terminalBlock M i)-2*zRank M (terminalBlock M i))

theorem positiveTerminal_mem (M : Matroid E) (i : TerminalIdx M) :
    i∈positiveTerminal M ↔ 0 < zCard (terminalBlock M i)-2*zRank M (terminalBlock M i) := by
  simp [positiveTerminal]

theorem terminal_parts_rank_card_sum (M : Matroid E) (s : Finset (TerminalIdx M)) :
    zRank M (terminalPart M s)=∑ j∈s,zRank M (terminalBlock M j) ∧
      zCard (terminalPart M s)=∑ j∈s,zCard (terminalBlock M j) := by
  induction s using Finset.induction_on with
  | empty => have r : terminalPart M ∅=∅ := by ext x; simp [terminalPart]
             simp [r,zRank,zCard]
  | insert j s hj ih =>
    rw [terminalPart_insert,Finset.sum_insert hj,Finset.sum_insert hj,zCard_union
      (terminalPart_disjoint_insert M j s hj),ih.2]
    refine ⟨?_,rfl⟩
    by_cases h : s.Nonempty
    · let A := terminalBlock M j
      let B := terminalPart M s
      let Q := M ↾ (A∪B)
      have qe : A∪B=Q.E := rfl
      have rs : RankSplit (zRank Q) Q.E A B := by
        apply rankSplit_of_no_crossing_circuit (terminalBlock_nonempty M j) (terminalPart_nonempty M h)
          (terminalPart_disjoint_insert M j s hj) qe
        intro Z hZ
        have hI := ((restrict_isCircuit_iff (show A∪B⊆M.E from
          union_subset (fun x hx=>hx.choose) (terminalPart_ground M s))).mp hZ).1
        obtain ⟨x,hx⟩ := hI.nonempty
        rcases hZ.subset_ground hx with hxA|hxB
        · exact Or.inl (terminalBlock_circuit_inside M hI hx hxA)
        · exact Or.inr (terminalPart_circuit_inside M hI hx hxB)
      have a : zRank Q A=zRank M A := by simp [Q,zRank,M.restrict_eRk_eq subset_union_left]
      have b : zRank Q B=zRank M B := by simp [Q,zRank,M.restrict_eRk_eq subset_union_right]
      have ab : zRank Q Q.E=zRank M (A∪B) := by simp [Q,zRank]
      have H := rs.2.2.2.2
      rw [a,b,ab,ih.1] at H
      exact H.symm
    · have e := Finset.not_nonempty_iff_eq_empty.mp h
      rw [e]
      have R : terminalPart M ∅=∅ := by ext x; simp [terminalPart]
      simp [R]

#print axioms terminal_parts_rank_card_sum
end KiwiLean.Speyer.Structure.Cells
