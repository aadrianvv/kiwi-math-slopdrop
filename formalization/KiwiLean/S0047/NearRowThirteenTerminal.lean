import KiwiLean.S0047.NearRowAbsoluteCost
import KiwiLean.S0047.NearRowSplitCap
import Mathlib.Data.List.Sublists

/-! Only 128 terminal sublists matter for the prescribed finite near-column layer.
For degrees through 64 the whole split-class supremum is at most 36;
in the degree-27 hard edge, the sharper constant is four. -/
namespace KiwiLean.S0047.NearRow
open Finset YoungDiagram OAI.Saxl Equiv Equiv.Perm
noncomputable section

abbrev littleOdds : List ℕ := [13,11,9,7,5,3,1]

def packedCapOk (n q b : ℕ) : Bool := littleOdds.sublists.all fun s=>
  decide ((s.sum≤n ∧ ∀j∈s,j≤q) → terminalCost s≤b)

private theorem natural_filter_le (s : List ℕ) (f : ℕ→Bool) : (s.filter f).sum≤s.sum := by
  induction s with
  | nil=>simp
  | cons k s ih=>by_cases h : f k=true <;> simp [h] <;> omega

private theorem sorted_sublist {s : List ℕ} (sort : s.SortedGE) (nd : s.Nodup)
    (odd : ∀j∈s,Odd j) (small : ∀j∈s,j≤13) : s ∈ littleOdds.sublists := by
  apply List.mem_sublists.mpr
  apply List.sublist_of_subperm_of_sortedGE _ sort (by decide : littleOdds.SortedGE)
  apply List.subperm_of_subset nd
  intro j hj
  obtain ⟨i,hi⟩:=odd j hj
  have h:=small j hj
  simp only [littleOdds,List.mem_cons]
  omega

private theorem split_data {n : ℕ} (g : Perm (Fin n)) (split : Assoc.distinctOdd (n:=n) g.cycleType) :
    g.partition.parts.Nodup ∧ ∀j∈g.partition.parts,Odd j := by
  obtain ⟨odd,fix,mult⟩:=split
  refine ⟨Multiset.nodup_iff_count_le_one.mpr ?_,?_⟩
  · intro j
    by_cases one : j=1
    · subst j;rw [count_one_parts_partition,Fintype.card_fin];rw [sum_cycleType] at fix;omega
    · exact (count_parts_partition_of_ne_one g one).le.trans (mult j)
  · intro j hj
    by_cases one : j=1
    · subst j;decide
    · exact odd j (Multiset.count_pos.mp (by rw [←count_parts_partition_of_ne_one g one];exact Multiset.count_pos.mpr hj))

/-- Actual original Specht-module character, for each split permutation, from 128 small sublists. -/
theorem true_thirteen_cap {d n q b : ℕ} {μ : YoungDiagram} (t : Tableau d μ)
    (dn : d≤n) (lo : gate μ≤q) (qh : q≤13) (check : packedCapOk n q b=true)
    (g : Perm (Fin d)) (split : Assoc.distinctOdd (n:=d) g.cycleType) :
    ‖(spechtRep t).character g‖≤(b:ℝ) := by
  let c:=g.partition.parts.sort (·≥·)
  let s:=c.filter (fun j=>decide (j≤q))
  have W : (c:Multiset ℕ)=g.partition.parts:=Multiset.sort_eq _ _
  have U : c.sum=d:=by simpa only [Multiset.sum_coe,Fintype.card_fin] using (congrArg Multiset.sum W).trans g.partition.parts_sum
  have S : μ.card=c.sum:=by rw [U];simpa using (Fintype.card_congr t).symm
  obtain ⟨nd,odd⟩:=split_data g split
  have N : c.Nodup:=by change (c:Multiset ℕ).Nodup;rw [W];exact nd
  have O (j : ℕ) (hj : j∈c):Odd j:=odd j (W ▸ (show j∈(c:Multiset ℕ) from hj))
  have sort : c.SortedGE:=List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)
  have SR : s.Sublist c:=List.filter_sublist
  have small (j : ℕ) (hj : j∈s) : j≤q:=of_decide_eq_true (List.mem_filter.mp hj).2
  have hs : s∈littleOdds.sublists:=sorted_sublist (List.sortedGE_iff_pairwise.mpr (sort.pairwise.sublist SR))
    (N.sublist SR) (fun j hj=>O j (SR.subset hj)) (fun j hj=>(small j hj).trans qh)
  have cut : terminalCost s≤b:= (of_decide_eq_true (List.all_eq_true.mp check s hs))
    ⟨(natural_filter_le c _).trans (U.le.trans dn),small⟩
  have H:=true_rim_cost q c μ (fun j hj=>by obtain ⟨i,hi⟩:=O j hj;omega) S lo
  rw [trim_sorted q sort] at H
  have bound : |mnRows μ.rowLens c|≤(b:ℤ):=H.trans (by exact_mod_cast cut)
  rw [←mnRows_eq_OAI_character t g]
  change ‖(mnRows μ.rowLens c:ℂ)‖≤(b:ℝ)
  rw [Complex.norm_intCast,←Int.cast_abs]
  exact_mod_cast bound

set_option maxRecDepth 10000 in
private theorem test27 : packedCapOk 27 13 4=true:=by decide +kernel
set_option maxRecDepth 10000 in
private theorem test64 : packedCapOk 64 13 36=true:=by decide +kernel

theorem actual_twenty_seven_cap {μ : YoungDiagram} (t : Tableau 27 μ) (H : gate μ≤13)
    (g : Perm (Fin 27)) (sp : Assoc.distinctOdd (n:=27) g.cycleType) :
    ‖(spechtRep t).character g‖≤4:=true_thirteen_cap t le_rfl H le_rfl test27 g sp

theorem actual_sixty_four_cap {d : ℕ} (hd : d≤64) {μ : YoungDiagram} (t : Tableau d μ) (H : gate μ≤13)
    (g : Perm (Fin d)) (sp : Assoc.distinctOdd (n:=d) g.cycleType) :
    ‖(spechtRep t).character g‖≤36:=true_thirteen_cap t hd H le_rfl test64 g sp

#print axioms true_thirteen_cap
#print axioms actual_twenty_seven_cap
#print axioms actual_sixty_four_cap
end
end KiwiLean.S0047.NearRow
