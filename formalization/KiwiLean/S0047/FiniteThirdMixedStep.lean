import KiwiLean.S0047.FiniteThirdMixedShape

/-! Horizontal extensions of the second possible intermediate shape
are accounted for by the old tests, except at the mixed target. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Finset Shape
noncomputable section
open scoped Classical

variable {n : ℕ}

lemma mixed_step (hn : 0 < n) {μ ν : YoungDiagram} (size : μ.card = n+3)
    (w : μ.rowLen 0 = 3) (h : μ.colLen 0 = n) (sz : ν.card = n+3) (ne : μ ≠ ν)
    (P : ν.InterlacedBy (partitionDiagram (conjugateHook (n+1) 1 (by omega)))) :
    ν.InterlacedBy (partitionDiagram (signPartition hn)) ∨
    ν.transpose.InterlacedBy (partitionDiagram (flatPartition (show 0 < n+1 by omega))) := by
  let β := partitionDiagram (conjugateHook (n+1) 1 (by omega))
  have V (i : ℕ) : β.rowLen i = if i = 0 then 2 else if i < n then 1 else 0 := by
    change (YoungDiagram.ofPartition _).rowLen i = _
    rw [hook_row,Nat.add_sub_cancel]
  have H : n ≤ ν.colLen 0 := by
    have le : β ≤ ν := (show HorizontalStrip β ν from by
      rwa [geometric_interlace,←interlacedBy_iff]).1
    have A : (n-1,0) ∈ β := by
      rw [mem_iff_lt_colLen]
      unfold β
      rw [column_height]
      omega
    have := mem_iff_lt_colLen.mp (show (n-1,0) ∈ ν from le A)
    omega
  rw [interlacedBy_iff] at P
  by_cases small : ν.rowLen 1 ≤ 1
  · left
    rw [interlacedBy_iff]
    intro i
    have D : ν.rowLen (i+1) ≤ β.rowLen i ∧ β.rowLen i ≤ ν.rowLen i := P i
    rw [V] at D
    change ν.rowLen (i+1) ≤ (YoungDiagram.ofPartition (conjugateHook n 0 hn)).rowLen i ∧
      (YoungDiagram.ofPartition (conjugateHook n 0 hn)).rowLen i ≤ ν.rowLen i
    rw [hook_row]
    by_cases z : i = 0
    · subst i
      simp only [ite_true,zero_add] at D ⊢
      omega
    simp only [z,ite_false,Nat.sub_zero] at D ⊢
    exact D
  right
  have thin : ν.rowLen 0 ≤ 2 := by
    by_contra! wide
    exact ne (mixed_shape_eq size w h sz wide H (by omega))
  have low : 2 ≤ ν.colLen 1 :=
    mem_iff_lt_colLen.mp (show (1,1) ∈ ν from mem_iff_lt_rowLen.mpr (by omega))
  have high : ν.colLen 1 ≤ 2 := by
    by_contra! l
    have D : ν.rowLen 2 ≤ β.rowLen 1 := (P 1).1
    rw [V] at D
    have := mem_iff_lt_rowLen.mp (show (2,1) ∈ ν from mem_iff_lt_colLen.mpr l)
    split_ifs at D <;> omega
  have S := two_cols thin
  rw [interlacedBy_iff]
  intro i
  by_cases z : i = 0
  · subst i
    rw [flat_base,rowLen_transpose,rowLen_transpose,zero_add]
    omega
  rw [rowLen_zero_of_height_le (partitionDiagram (flatPartition (show 0 < n+1 by omega))) (i:=i) (by rw [flat_height];omega),
    rowLen_zero_of_height_le ν.transpose (i:=i+1) (by rw [colLen_transpose];omega)]
  simp

#print axioms mixed_step
end
end KiwiLean.S0047.CriticalHook
