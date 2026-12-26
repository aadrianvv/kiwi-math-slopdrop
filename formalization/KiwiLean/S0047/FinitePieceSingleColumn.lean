import KiwiLean.S0047.FiniteDirectPieces
import KiwiLean.S0047.SignMultiplicityLocation
import KiwiLean.S0047.FiniteEvenCoreGeometry

/-! A one-column target costs only the self-conjugacy check of the source. -/
namespace KiwiLean.S0047.FiniteCore.Pieces
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape

theorem single_column {u : List ℕ} {d : ℕ} (size : u.sum = d) (pos : 0 < d)
    (turn : ConjugateTable u u) : SomeSign (rowsShape u) (columnShape [d]) := by
  refine ⟨signFlip (rowsShape u),?_,?_⟩
  · rw [rowsShape,YoungDiagram.card_transpose,columnShape_card,columnShape_card,size]
    simp
  intro n a t
  have E : (columnShape [d]).rowLen 0 = 1 := by simp [columnShape_rowLen,pos]
  rw [(self_conjugate_sign_location (source_turn turn) a t E).1]
  decide

#print axioms single_column
end
end KiwiLean.S0047.FiniteCore.Pieces
