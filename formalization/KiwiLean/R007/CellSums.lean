import KiwiLean.R007.Durfee
/-! Prefix sums count genuine cells; the min-plus dual bound is attained at
the end of the next row. No graph-realization statement is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open YoungDiagram Finset
def firstRows (μ:YoungDiagram)(k:ℕ):Finset (ℕ×ℕ) := μ.cells.filter (fun z=>z.1<k)
def firstCols (μ:YoungDiagram)(j:ℕ):Finset (ℕ×ℕ) := μ.cells.filter (fun z=>z.2<j)
def rowPrefix (μ:YoungDiagram)(k:ℕ):ℕ := ∑i ∈ range k,μ.rowLen i
def colPrefix (μ:YoungDiagram)(j:ℕ):ℕ := ∑i ∈ range j,μ.colLen i
theorem rowPrefix_card (μ:YoungDiagram)(k:ℕ) : rowPrefix μ k = (firstRows μ k).card := by
  have E:firstRows μ k = (range k).biUnion μ.row := by
    ext z
    simp [firstRows,mem_row_iff,and_comm]
  have dis:((range k : Finset ℕ):Set ℕ).PairwiseDisjoint μ.row := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro z a b
    exact ne ((mem_row_iff.mp a).2.symm.trans (mem_row_iff.mp b).2)
  rw [E,Finset.card_biUnion dis]
  exact Finset.sum_congr rfl fun _ _=>μ.rowLen_eq_card
theorem colPrefix_card (μ:YoungDiagram)(k:ℕ) : colPrefix μ k = (firstCols μ k).card := by
  have E:firstCols μ k = (range k).biUnion μ.col := by
    ext z
    simp [firstCols,mem_col_iff,and_comm]
  have dis:((range k : Finset ℕ):Set ℕ).PairwiseDisjoint μ.col := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro z a b
    exact ne ((mem_col_iff.mp a).2.symm.trans (mem_col_iff.mp b).2)
  rw [E,Finset.card_biUnion dis]
  exact Finset.sum_congr rfl fun _ _=>μ.colLen_eq_card
@[simp] theorem prefix_transpose (μ:YoungDiagram)(k:ℕ):
    rowPrefix μ.transpose k=colPrefix μ k := by simp [rowPrefix,colPrefix]
@[simp] theorem colPrefix_transpose (μ:YoungDiagram)(k:ℕ):
    colPrefix μ.transpose k=rowPrefix μ k := by simp [rowPrefix,colPrefix]
theorem prefix_dual_bound (μ:YoungDiagram)(k j:ℕ):
    rowPrefix μ k+colPrefix μ j ≤ μ.card+k*j := by
  let R:=firstRows μ k
  let C:=firstCols μ j
  have hu:R∪C ⊆ μ.cells := by
    exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hi:R∩C ⊆ range k ×ˢ range j := by
    intro z hz
    obtain ⟨a,b⟩:=mem_inter.mp hz
    exact mem_product.mpr ⟨mem_range.mpr (mem_filter.mp a).2,mem_range.mpr (mem_filter.mp b).2⟩
  have a:=Finset.card_le_card hu
  have b:=Finset.card_le_card hi
  simp only [card_product,card_range] at b
  rw [rowPrefix_card,colPrefix_card]
  change R.card+C.card ≤ μ.cells.card+k*j
  rw [←Finset.card_union_add_card_inter]
  exact Nat.add_le_add a b
theorem prefix_dual_contact (μ:YoungDiagram)(k:ℕ):
    rowPrefix μ k+colPrefix μ (μ.rowLen k)=μ.card+k*μ.rowLen k := by
  let j:=μ.rowLen k
  let R:=firstRows μ k
  let C:=firstCols μ j
  have hu:R∪C=μ.cells := by
    ext z
    rcases z with ⟨i,t⟩
    change ((i,t)∈R∪C) ↔ (i,t)∈μ
    simp only [R,C,j,firstRows,firstCols,mem_union,mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro h
      by_cases e:i<k
      · exact Or.inl ⟨h,e⟩
      · exact Or.inr ⟨h,(mem_iff_lt_rowLen.mp h).trans_le (μ.rowLen_anti k i (Nat.le_of_not_gt e))⟩
  have hi:R∩C=range k ×ˢ range j := by
    ext z
    rcases z with ⟨i,t⟩
    simp only [R,C,j,firstRows,firstCols,mem_inter,mem_filter,mem_product,mem_range]
    constructor
    · exact fun h=>⟨h.1.2,h.2.2⟩
    · rintro ⟨a,b⟩
      have h:(i,t)∈μ:=mem_iff_lt_rowLen.mpr (b.trans_le (μ.rowLen_anti i k a.le))
      exact ⟨⟨h,a⟩,h,b⟩
  rw [rowPrefix_card,colPrefix_card]
  change R.card+C.card=μ.cells.card+k*j
  rw [←Finset.card_union_add_card_inter,hu,hi,card_product,card_range,card_range]
#print axioms rowPrefix_card
#print axioms colPrefix_card
#print axioms prefix_dual_bound
#print axioms prefix_dual_contact
end KiwiLean.R007