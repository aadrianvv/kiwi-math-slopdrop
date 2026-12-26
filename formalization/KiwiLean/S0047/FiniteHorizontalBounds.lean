import KiwiLean.S0047.FiniteIndependentRows

/-! A horizontal deletion is determined by the multiset of rows
where boxes were removed. All such rows are strict drops. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset YoungDiagram Shape
noncomputable section
open scoped Classical

variable {α β : YoungDiagram}

def lostRows (α β : YoungDiagram) := (α.cells \ β.cells).val.map Prod.fst

lemma lost_count (le : β.cells ⊆ α.cells) (i : ℕ) :
    (lostRows α β).count i + β.rowLen i = α.rowLen i := by
  rw [lostRows,Multiset.count_map,rowLen_eq_card,rowLen_eq_card]
  have E : ((α.cells \ β.cells).filter (fun z => i = z.1)) = α.row i \ β.row i := by
    ext z
    simp [YoungDiagram.row,eq_comm]
    tauto
  change ((α.cells \ β.cells).filter (fun z => i = z.1)).card + _ = _
  rw [E,card_sdiff_add_card_eq_card]
  exact filter_subset_filter _ le

lemma horizontal_bound {n r : ℕ} (size : α.card = n+r) :
    (univ.filter (fun b : Nat.Partition n => α.InterlacedBy (partitionDiagram b))).card ≤
    ((rowDrops α.rowLens).sym r).card := by
  let L := univ.filter (fun b : Nat.Partition n => α.InterlacedBy (partitionDiagram b))
  have sub (b : Nat.Partition n) (hb : b ∈ L) : (partitionDiagram b).cells ⊆ α.cells := by
    have H := (mem_filter.mp hb).2
    rw [interlacedBy_iff,←geometric_interlace] at H
    exact H.1
  have pick (b : Nat.Partition n) (hb : b ∈ L) :
      ∃ m ∈ (rowDrops α.rowLens).sym r, (m : Multiset ℕ) = lostRows α (partitionDiagram b) := by
    have sz : (lostRows α (partitionDiagram b)).card = r := by
      rw [lostRows,Multiset.card_map,←card_def,card_sdiff_of_subset (sub b hb)]
      change α.card - (partitionDiagram b).card = _
      rw [size,show (partitionDiagram b).card = n from card_ofPartition b]
      omega
    refine ⟨⟨_,sz⟩,mem_sym_iff.mpr ?_,rfl⟩
    intro i hi
    have J := (interlacedBy_iff.mp (mem_filter.mp hb).2 i).1
    have K := lost_count (sub b hb) i
    have A : 0 < (lostRows α (partitionDiagram b)).count i := Multiset.count_pos.mpr hi
    rw [mem_drops]
    omega
  choose! f good eq using pick
  apply card_le_card_of_injOn f good
  intro b hb c hc H
  apply partitionDiagram_injective
  apply eq_of_rows
  intro i
  have E := lost_count (sub b hb) i
  rw [←eq b hb,H,eq c hc] at E
  have J := lost_count (sub c hc) i
  omega

theorem pair_diagonal_upper {n : ℕ} (a : Tableau (n+2) α) (ha : α.transpose = α) (p : Bool) :
    (pairTest true (splitClass a p).val).re ≤ (((rowDrops α.rowLens).sym 2).card:ℝ) := by
  have size : α.card = n+2 := by simpa using (Fintype.card_congr a).symm
  rw [pair_formula a ha]
  simp only [pairTerm,ite_true,←sum_filter,sum_const,nsmul_eq_mul,mul_one,Complex.natCast_re]
  exact_mod_cast horizontal_bound size

#print axioms pair_diagonal_upper
end
end KiwiLean.S0047.CriticalHook
