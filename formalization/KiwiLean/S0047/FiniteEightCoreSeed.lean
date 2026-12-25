import KiwiLean.S0047.FiniteSixCoreSeed
/-! An eight-box seed is needed only for degree twenty's balanced rectangle.
Both seed intervals use the genuine complex Specht character formula. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape
private def seed : YoungDiagram:=ofRowLens [4,2,1,1] (by decide)
private theorem seed_rows : seed.rowLens=[4,2,1,1]:=rowLens_ofRowLens_eq_self (by decide)
private theorem seed_card : seed.card=8:=by rw [←sum_rowLens_eq_card,seed_rows];decide
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 15000 in
private theorem numerators:∀p:Bool,0<quickRowNumerator 8 tenChar [4,2,1,1] [5,3] p ∧
  0<quickRowNumerator 8 tenChar [4,2,1,1] [4,4] p:=by decide +kernel

theorem eight_both (j:ℕ) (H:j=3 ∨ j=4):Both (rowsShape [4,2,1,1]) (twoRow 8 j):=by
  rw [←seed_rows,rowsShape_rowLens]
  have fit:2*j≤8:=by omega
  let a:=canonicalTableau seed seed_card
  let t:=canonicalTableau (twoRow 8 j) (twoRow_card fit)
  have ev:RowEvaluatorCorrect 10 tenChar:=compactChar_correct 0
  intro p
  apply Occurs.from_one a t
  apply signedMultiplicity_pos_of_rowNumerator a t p tenChar (ev.genuine (by decide) a) (ev.genuine (by decide) t)
  rw [seed_rows,twoRow_rows (by omega:0<j) fit,←quickRowNumerator_eq]
  rcases H with rfl|rfl
  · exact (numerators p).1
  · exact (numerators p).2
#print axioms eight_both
end
end KiwiLean.S0047.FiniteCore
