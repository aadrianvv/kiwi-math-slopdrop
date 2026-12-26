import KiwiLean.S0047.NearRowLongCycle
import KiwiLean.S0047.SmallOddTerminal
import KiwiLean.S0047.SplitAssociatorSigns
import KiwiLean.S0047.SpechtRowCharacter
import TauCeti.GroupTheory.Perm.Partition

/-! A uniform every-degree bound: at a split alternating-group class, every
Specht character with at most six boxes below the top row lies in {0,±1}.
There is no character oracle and no degree-by-degree verification. -/
namespace KiwiLean.S0047.NearRow
open Finset YoungDiagram OAI.Saxl Equiv Equiv.Perm
noncomputable section

private theorem cut_cap {c : List ℕ} (sort : c.SortedGE) (nd : c.Nodup) (odd : ∀j∈c,Odd j)
    (μ : YoungDiagram) (size : μ.card=c.sum) (low : gate μ≤6) : |mnRows μ.rowLens c|≤1 := by
  induction c generalizing μ with
  | nil => exact small_odd_terminal size sort nd odd (by simp)
  | cons k s ih =>
    by_cases big : 6<k
    · apply long_step (q:=6) (by simpa only [List.sum_cons] using size) low big 1
      intro ν A D
      exact ih (List.sortedGE_cons.mp sort).2 (List.nodup_cons.mp nd).2
        (fun j hj=>odd j (List.mem_cons_of_mem k hj)) ν A D
    · apply small_odd_terminal size sort nd odd
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hs
      · omega
      · have := (List.sortedGE_cons.mp sort).1 j hs
        omega

private theorem full_distinct {n : ℕ} (g : Perm (Fin n)) (split : Assoc.distinctOdd (n:=n) g.cycleType) :
    g.partition.parts.Nodup ∧ ∀j∈g.partition.parts,Odd j := by
  obtain ⟨odd,fix,mult⟩:=split
  refine ⟨Multiset.nodup_iff_count_le_one.mpr ?_,?_⟩
  · intro j
    by_cases one : j=1
    · subst j
      rw [count_one_parts_partition,Fintype.card_fin]
      rw [sum_cycleType] at fix
      omega
    · exact (count_parts_partition_of_ne_one g one).le.trans (mult j)
  · intro j hj
    by_cases one : j=1
    · subst j;decide
    · apply odd j
      apply Multiset.count_pos.mp
      rw [←count_parts_partition_of_ne_one g one]
      exact Multiset.count_pos.mpr hj

/-- The two original signs of the transposed Specht are therefore controlled
by the single untransposed difference, with additive loss just ONE. -/
theorem near_row_split_cap {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ) (low : gate μ≤6)
    (g : Perm (Fin n)) (split : Assoc.distinctOdd (n:=n) g.cycleType) :
    ‖(spechtRep t).character g‖≤1 := by
  let c:=g.partition.parts.sort (·≥·)
  have W : (c:Multiset ℕ)=g.partition.parts := Multiset.sort_eq _ _
  have S : μ.card=c.sum := by
    have H := congrArg Multiset.sum W
    have E : μ.card=n := by simpa using (Fintype.card_congr t).symm
    simpa [E] using (H.trans g.partition.parts_sum).symm
  obtain ⟨nd,odd⟩:=full_distinct g split
  have N : c.Nodup := by change (c:Multiset ℕ).Nodup; rw [W]; exact nd
  have H := cut_cap (List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)) N
    (fun j hj => odd j (W ▸ (show j∈(c:Multiset ℕ) from hj))) μ S low
  rw [←mnRows_eq_OAI_character t g]
  change ‖(mnRows μ.rowLens c:ℂ)‖≤1
  change |mnRows μ.rowLens c|≤1 at H
  rw [Complex.norm_intCast,←Int.cast_abs]
  exact_mod_cast H

theorem all_transposed_bounds {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α)
    (self : α.transpose=α) (t : Tableau n μ) (low : gate μ≤6) (b : Bool) :
    |(signedMultiplicity a t true:ℝ)-(signedMultiplicity a t false:ℝ)| ≤
    2*(signedMultiplicity a (transposeTableau t) b:ℝ)+1 :=
  Assoc.transposed_multiplicity_bound a self t b _ zero_le_one (near_row_split_cap t low)

#print axioms near_row_split_cap
#print axioms all_transposed_bounds
end
end KiwiLean.S0047.NearRow
