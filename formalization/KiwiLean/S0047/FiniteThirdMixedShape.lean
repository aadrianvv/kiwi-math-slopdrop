import KiwiLean.S0047.FiniteThirdMixedPieri
import KiwiLean.S0047.FiniteThirdAltWidth

/-! The two possible one-box extensions of a column, and the
unique width-three shape with three boxes off the first column. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Finset Shape
noncomputable section

variable {n : ℕ}

lemma extend_column (hn : 0 < n) (b : Nat.Partition (n+1))
    (le : partitionDiagram (signPartition hn) ≤ partitionDiagram b) :
    b = signPartition (show 0 < n+1 by omega) ∨ b = conjugateHook (n+1) 1 (by omega) := by
  let β := partitionDiagram b
  have B : β.card = n+1 := card_ofPartition b
  have H : n ≤ β.colLen 0 := by
    have V : (n-1,0) ∈ partitionDiagram (signPartition hn) := by
      rw [mem_iff_lt_colLen,signPartition,column_height]
      omega
    have : n-1 < β.colLen 0 := mem_iff_lt_colLen.mp (le V)
    omega
  by_cases W : 2 ≤ β.rowLen 0
  · right
    apply partitionDiagram_injective
    symm
    apply YoungGraph.diagram_ext_cells
    apply Finset.eq_of_subset_of_card_le
    · rintro ⟨i,j⟩ h
      change (i,j) ∈ YoungDiagram.ofPartition (conjugateHook (n+1) 1 _) at h
      change (i,j) ∈ β
      rw [mem_iff_lt_rowLen,hook_row] at h
      split_ifs at h with z k
      · subst i
        exact mem_iff_lt_rowLen.mpr (by omega)
      · have : j = 0 := by omega
        subst j
        exact mem_iff_lt_colLen.mpr (by omega)
      omega
    exact B.le.trans (card_ofPartition _).ge
  left
  apply partitionDiagram_injective
  apply thin_eq (show β.rowLen 0 ≤ 2 by omega)
  · rw [signPartition,column_width]
    decide
  · exact B.trans (card_ofPartition _).symm
  have L := two_cols (show β.rowLen 0 ≤ 2 by omega)
  have Z : β.colLen 1 = 0 := by
    by_contra! h
    have := mem_iff_lt_rowLen.mp (show (0,1) ∈ β from mem_iff_lt_colLen.mpr (by omega))
    omega
  change β.colLen 0 = _
  rw [signPartition,column_height]
  omega

lemma mixed_shape_eq {μ ν : YoungDiagram} (size : μ.card = n+3)
    (w : μ.rowLen 0 = 3) (h : μ.colLen 0 = n) (sz : ν.card = n+3)
    (wide : 3 ≤ ν.rowLen 0) (tall : n ≤ ν.colLen 0) (mid : 2 ≤ ν.rowLen 1) :
    μ = ν := by
  have S : μ.colLen 0 + μ.colLen 1 + μ.colLen 2 = μ.card := by
    have E := rowPrefix_eq_card μ.transpose (k:=3) (by rw [colLen_transpose,w])
    simpa only [rowPrefix,sum_range_succ,sum_range_zero,rowLen_transpose,card_transpose,
      zero_add] using E
  have B := μ.colLen_anti 1 2 (by decide)
  have L := mem_iff_lt_colLen.mp (show (0,2) ∈ μ from mem_iff_lt_rowLen.mpr (by omega))
  apply YoungGraph.diagram_ext_cells
  apply Finset.eq_of_subset_of_card_le
  · rintro ⟨i,j⟩ hit
    change (i,j) ∈ μ at hit
    change (i,j) ∈ ν
    have J := mem_iff_lt_rowLen.mp hit
    have I := mem_iff_lt_colLen.mp hit
    have := μ.rowLen_anti 0 i (Nat.zero_le _)
    by_cases q : j = 0
    · subst j
      exact mem_iff_lt_colLen.mpr (by omega)
    by_cases z : i = 0
    · subst i
      exact mem_iff_lt_rowLen.mpr (by omega)
    have c : j = 1 := by
      by_contra! ne
      have : j = 2 := by omega
      subst j
      omega
    subst j
    have : i = 1 := by omega
    subst i
    exact mem_iff_lt_rowLen.mpr (by omega)
  exact sz.le.trans size.ge

#print axioms mixed_shape_eq
#print axioms extend_column
end
end KiwiLean.S0047.CriticalHook
