module

public import KiwiLean.SpeyerP2bcSupport.P2bPositiveRayAnchor

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem terminal_component_excess_nonneg (M : Matroid E) (hc : cleanGround M)
    (hp : rankTop M≠0) (j : TerminalIdx M) :
    0 ≤ zCard (terminalBlock M j)-2*zRank M (terminalBlock M j) := by
  have H := terminal_component_top_nonzero M hc hp j
  have Z := (rankTop_crowd_bound (M ↾ terminalBlock M j) H ∅ (empty_subset _)).1
  have X : zRank (M ↾ terminalBlock M j) (terminalBlock M j)=zRank M (terminalBlock M j) := by
    simp only [zRank,M.restrict_eRk_eq Subset.rfl]
  rw [restrict_ground_eq,X] at Z
  have Z' : zRank (M ↾ terminalBlock M j) ∅=0 := by simp [zRank]
  rw [Z',ncard_empty,Int.natCast_zero,mul_zero,sub_zero,←zCard_ncard] at Z
  exact Z

theorem terminal_positive_part_eq_of_balanced_split (M : Matroid E) {A B : Set E}
    (h : RankSplit (zRank M) M.E A B)
    (hc : cleanGround M) (hp : rankTop M≠0)
    (hA : zCard A=2*zRank M A)
    (hB : ∀ q : TerminalIdx (M ↾ B),
      0 < zCard (terminalBlock (M ↾ B) q)-2*zRank (M ↾ B) (terminalBlock (M ↾ B) q)) :
    terminalPart M (positiveTerminal M)=B := by
  classical
  let : Fintype (TerminalIdx M) := Fintype.ofFinite _
  let a := Finset.univ.filter (fun i=>terminalBlock M i⊆A)
  let b := Finset.univ.filter (fun i=>terminalBlock M i⊆B)
  have EA : terminalPart M a=A := terminalPart_rankSplit_left M h
  have hs : RankSplit (zRank M) M.E B A :=
    ⟨h.2.1,h.1,h.2.2.1.symm,(union_comm _ _).trans h.2.2.2.1,
      (add_comm _ _).trans h.2.2.2.2⟩
  have EB : terminalPart M b=B := terminalPart_rankSplit_left M hs
  have abs := terminal_parts_rank_card_sum M a
  rw [EA] at abs
  have sum : ∑ j∈a,(zCard (terminalBlock M j)-2*zRank M (terminalBlock M j))=0 := by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,←abs.1,←abs.2,hA,sub_self]
  have zA (i : TerminalIdx M) (hi : terminalBlock M i⊆A) :
      zCard (terminalBlock M i)-2*zRank M (terminalBlock M i)=0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>terminal_component_excess_nonneg M hc hp j)).mp
      sum i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  have pB (i : TerminalIdx M) (hi : i∈b) :
      0 < zCard (terminalBlock M i)-2*zRank M (terminalBlock M i) := by
    obtain ⟨j,hj⟩ := (terminalPart_componentEquiv M b).surjective ⟨i,hi⟩
    have H := retained_component_block M b j
    rw [hj] at H
    change terminalBlock (M ↾ terminalPart M b) j=terminalBlock M i at H
    have K : 0 < zCard (terminalBlock (M ↾ terminalPart M b) j)-
        2*zRank (M ↾ terminalPart M b) (terminalBlock (M ↾ terminalPart M b) j) := by
      exact (congrArg (fun U : Set E => ∀ q : TerminalIdx (M ↾ U),
        0 < zCard (terminalBlock (M ↾ U) q)-2*zRank (M ↾ U) (terminalBlock (M ↾ U) q)) EB).mpr hB j
    have e : zRank (M ↾ terminalPart M b) (terminalBlock M i)=zRank M (terminalBlock M i) := by
      have sub : terminalBlock M i⊆terminalPart M b := EB.symm ▸ (Finset.mem_filter.mp hi).2
      simp only [zRank,M.restrict_eRk_eq sub]
    rwa [H,e] at K
  have pe : positiveTerminal M=b := by
    ext i
    rw [positiveTerminal_mem]
    refine ⟨fun hpos=>?_,pB i⟩
    have H := (terminalBlock_side_of_rankSplit M h i).resolve_left (fun H=>ne_of_gt hpos (zA i H))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩
  rw [pe,EB]

#print axioms terminal_positive_part_eq_of_balanced_split
end KiwiLean.Speyer.Structure.Cells
