import KiwiLean.S0047.FiniteTwistEnds
import KiwiLean.S0047.FiniteDirectPieces
import KiwiLean.S0047.ColumnPacketFrequency
import KiwiLean.S0047.SignTransfer

/-! A tall target can be turned for ordinary support in a self-conjugate square. -/
namespace KiwiLean.S0047.FiniteCore.Pieces
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist

theorem turn_support {u c d : List ℕ} (source : ShortTurn u u) (target : ShortTurn c d)
    (support : SomeSign (rowsShape u) (columnShape d)) :
    SomeSign (rowsShape u) (columnShape c) := by
  obtain ⟨p,h,occ⟩ := support
  have E : (columnShape c).transpose = columnShape d := by
    have H := source_turn (short_turn target)
    rw [rowsShape,transpose_transpose,rowsShape] at H
    rw [H,transpose_transpose]
  rw [←E,YoungDiagram.card_transpose] at h
  let a := canonicalTableau _ h
  let t := canonicalTableau (columnShape c) rfl
  apply SomeSign.of_ordinary a t
  rw [self_conjugate_square_transpose a (source_turn (short_turn source)) t]
  have P := signedMultiplicity_sum a (transposeTableau t)
  rw [←E] at occ
  have O := occ _ a (transposeTableau t)
  cases p <;> omega

theorem row_support {u c d : List ℕ} (source : ShortTurn u d)
    (size : u.sum = c.sum) (pos : 0 < c.sum) (short : ∀ i ∈ c, i ≤ 2)
    (frequency : ∀ i ∈ List.range u.length, (i+1)*d.count (i+1) ≤ c.length)
    (nonzero : ∀ i ∈ c, 0 < i) : SomeSign (rowsShape u) (columnShape c) := by
  let a := canonicalTableau (rowsShape u) (show (rowsShape u).card = c.sum by
    rw [rowsShape,YoungDiagram.card_transpose,columnShape_card,size])
  let t := canonicalTableau _ (columnShape_card c)
  apply SomeSign.of_ordinary a t
  apply two_row_ordinary_of_packets pos a t (bounded short)
  have E : (rowsShape u).transpose.rowLens = d := by
    rw [source_turn (short_turn source)]
    exact col_read source.1 source.2.1
  have H : (rowsShape u).colLen 0 ≤ u.length := by
    rw [rowsShape,colLen_transpose,columnShape_rowLen]
    exact List.countP_le_length
  intro k
  rw [E,columnShape_rowLen]
  rw [List.countP_eq_length.mpr (by simpa using nonzero)]
  exact frequency _ (List.mem_range.mpr (k.isLt.trans_le H))

#print axioms turn_support
#print axioms row_support
end
end KiwiLean.S0047.FiniteCore.Pieces
