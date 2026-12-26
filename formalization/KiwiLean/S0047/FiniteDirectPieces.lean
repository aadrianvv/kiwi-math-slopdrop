import KiwiLean.S0047.FiniteDonorReach
import KiwiLean.S0047.FiniteSixtyOneSource

/-! A pair of elementary pieces can be joined using horizontal target
addition and optional conjugation of the new source. -/
namespace KiwiLean.S0047.FiniteCore.Pieces
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 1000000

theorem dual {n : ℕ} (s a v : List ℕ)
    (sort : s.SortedGE) (pos : ∀ i ∈ s, 0 < i)
    (turn : ShortTurn a v) (size : s.sum = n) (size' : v.sum = n)
    (check : ∀ q : Bool, 0 < shortNumerator n s v q) :
    Both (rowsShape s) (columnShape a) := by
  let A := ofRowLens s sort
  let B := ofRowLens v turn.1
  have E : A.rowLens = s := rowLens_ofRowLens_eq_self pos
  have F : B.rowLens = v := rowLens_ofRowLens_eq_self turn.2.1
  have S : rowsShape s = A := by rw [←E,rowsShape_rowLens]
  have V : columnShape a = B := by
    have H := source_turn (short_turn turn)
    rw [rowsShape,transpose_transpose,←F,rowsShape_rowLens] at H
    exact H
  have C : A.card = n := by rw [←sum_rowLens_eq_card,E,size]
  have D : B.card = n := by rw [←sum_rowLens_eq_card,F,size']
  let r := canonicalTableau A C
  let t := canonicalTableau B D
  rw [S,V]
  intro q
  apply Occurs.from_one r t
  apply signedMultiplicity_pos_of_rowNumerator r t q shorterEndpoint (shorter_genuine r) (shorter_genuine t)
  rw [E,F,←short_numerator_eq]
  exact check q

theorem pair {u w s a v y : List ℕ}
    (H : Both (rowsShape u) (columnShape w))
    (A : SomeSign (rowsShape s) (columnShape a))
    (turn : (u++s).Perm v ∨ ShortTurn (u++s) v)
    (pack : (w++a).Perm y) : Both (rowsShape v) (columnShape y) := by
  have S : vAdd (rowsShape u) (rowsShape s) = rowsShape v ∨
      (vAdd (rowsShape u) (rowsShape s)).transpose = rowsShape v := by
    rw [←rowsShape_append]
    exact turn.imp rowsShape_perm (fun x => source_turn (short_turn x))
  have E : hAdd (columnShape w) (columnShape a) = columnShape y := by
    apply eq_of_rows
    intro k
    rw [hAdd_row,columnShape_rowLen,columnShape_rowLen,columnShape_rowLen,←pack.countP_eq,
      List.countP_append]
  have T := H.vertical A
  rw [E] at T
  rcases S with R|R
  · rwa [←R]
  rw [←R]
  exact fun q => (T q).source_transpose

theorem single {u w s a v y : List ℕ}
    (H : SomeSign (rowsShape u) (columnShape w))
    (A : SomeSign (rowsShape s) (columnShape a))
    (turn : (u++s).Perm v ∨ ShortTurn (u++s) v)
    (pack : (w++a).Perm y) : SomeSign (rowsShape v) (columnShape y) := by
  have S : vAdd (rowsShape u) (rowsShape s) = rowsShape v ∨
      (vAdd (rowsShape u) (rowsShape s)).transpose = rowsShape v := by
    rw [←rowsShape_append]
    exact turn.imp rowsShape_perm (fun x => source_turn (short_turn x))
  have E : hAdd (columnShape w) (columnShape a) = columnShape y := by
    apply eq_of_rows
    intro k
    rw [hAdd_row,columnShape_rowLen,columnShape_rowLen,columnShape_rowLen,←pack.countP_eq,
      List.countP_append]
  have T := H.vertical A
  rw [E] at T
  rcases S with R|R
  · rwa [←R]
  rw [←R]
  obtain ⟨q,h⟩ := T
  exact ⟨q,h.source_transpose⟩

#print axioms dual
#print axioms pair
#print axioms single
end
end KiwiLean.S0047.FiniteCore.Pieces
