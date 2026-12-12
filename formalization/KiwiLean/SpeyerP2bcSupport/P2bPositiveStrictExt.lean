module

public import KiwiLean.SpeyerP2bcSupport.P2bSenderAllocationExact

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem terminalPart_inter_rank_sum (M : Matroid E) (s : Finset (TerminalIdx M)) (X : Set E) :
    zRank M (X∩terminalPart M s)=∑ j∈s,zRank M (X∩terminalBlock M j) := by
  induction s using Finset.induction_on with
  | empty => have r : terminalPart M ∅=∅ := by ext x; simp [terminalPart]
             simp [r,zRank]
  | insert j s hj ih =>
    rw [terminalPart_insert,Finset.sum_insert hj,inter_union_distrib_left]
    have H := (terminal_parts_rank_card_sum M (insert j s)).1
    rw [terminalPart_insert,Finset.sum_insert hj,←(terminal_parts_rank_card_sum M s).1] at H
    rw [←ih]
    exact rank_split_additive (by simp [zRank]) (zRank_submod M)
      (terminalPart_disjoint_insert M j s hj) H.symm inter_subset_right inter_subset_right

theorem terminalPart_deficit_inter_sum (M : Matroid E) (s : Finset (TerminalIdx M)) (X : Set E) :
    rankDeficit M (X∩terminalPart M s)=∑ j∈s,rankDeficit M (X∩terminalBlock M j) := by
  unfold rankDeficit
  rw [terminalPart_inter_rank_sum,terminalPart_inter_card_sum,Finset.sum_sub_distrib,Finset.mul_sum]

theorem positive_terminalPart_strict_deficit (M : Matroid E) (hc : cleanGround M)
    (hp : rankTop M≠0)
    (hpos : ∀ q : TerminalIdx M,0 < zCard (terminalBlock M q)-2*zRank M (terminalBlock M q))
    (s : Finset (TerminalIdx M)) {X : Set E} (hX : X⊂terminalPart M s) :
    rankDeficit M (terminalPart M s) < rankDeficit M X := by
  have P (i : TerminalIdx M) : rankDeficit M (terminalBlock M i) ≤ rankDeficit M (X∩terminalBlock M i) ∧
      (X∩terminalBlock M i ⊂ terminalBlock M i →
        rankDeficit M (terminalBlock M i) < rankDeficit M (X∩terminalBlock M i)) := by
    let B := terminalBlock M i
    let Q := M ↾ B
    have qh : Q.E=B := restrict_ground_eq
    have r (Y : Set E) (hY : Y⊆B) : rankDeficit Q Y=rankDeficit M Y := by
      change rankDeficit (M ↾ B) Y=_
      simp only [rankDeficit,zRank,M.restrict_eRk_eq hY]
    have H := terminal_component_top_nonzero M hc hp i
    have P' : 0 < rankTop Q := lt_of_le_of_ne (rankTop_nonneg Q) (Ne.symm H)
    have hpos' : rankDeficit Q Q.E<0 := by
      rw [qh,r B Subset.rfl]
      have h := hpos i
      change 0<zCard B-2*zRank M B at h
      unfold rankDeficit
      omega
    have C : CircuitConnected Q := component_restrict_connected M i
    have nQ : Q.E.Nonempty := qh.symm ▸ terminalBlock_nonempty M i
    have cQ : cleanGround Q := by
      by_contra hn
      apply H
      change rankTop Q=0
      rw [rankTop,actualG,ite_eq_right nQ.ne_empty,ite_eq_right hn]
      simp
    have qr := nonempty_clean_rank_pos Q cQ nQ
    have S (h : X∩B⊂B) : rankDeficit M B < rankDeficit M (X∩B) := by
      rw [←r B Subset.rfl,←r _ inter_subset_right,←qh]
      have h' : X∩B⊂Q.E := qh.symm ▸ h
      exact positive_excess_deficit_strict_all_proper Q C qr P' hpos' h'
    refine ⟨?_,S⟩
    by_cases h : X∩B=B
    · change rankDeficit M B ≤ rankDeficit M (X∩B)
      rw [h]
    · exact (S (inter_subset_right.ssubset_of_ne h)).le
  obtain ⟨i,hi,hn⟩ := Set.exists_of_ssubset hX
  obtain ⟨j,hij⟩ := (terminalPart_mem_iff M s i).mp hi
  let k := Quotient.mk (circuitSetoid M) ⟨i,j⟩
  have bic : X∩terminalBlock M k ⊂ terminalBlock M k := by
    apply inter_subset_right.ssubset_of_ne
    intro e
    have hk : i∈terminalBlock M k := ⟨j,rfl⟩
    exact hn (e.symm ▸ hk).1
  have EA : M.E∩terminalPart M s=terminalPart M s :=
    inter_eq_right.mpr (terminalPart_ground M s)
  have EB : X∩terminalPart M s=X := inter_eq_left.mpr hX.subset
  have S := terminalPart_deficit_inter_sum M s M.E
  rw [EA] at S
  have T := terminalPart_deficit_inter_sum M s X
  rw [EB] at T
  have bl (q : TerminalIdx M) : M.E∩terminalBlock M q=terminalBlock M q :=
    inter_eq_right.mpr (fun x hx=>hx.choose)
  simp only [bl] at S
  rw [S,T]
  exact Finset.sum_lt_sum (fun j _=>(P j).1) ⟨k,hij,(P k).2 bic⟩

#print axioms positive_terminalPart_strict_deficit
end KiwiLean.Speyer.Structure.Cells
