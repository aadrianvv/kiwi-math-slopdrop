import KiwiLean.S0047.FiniteNearRow
import KiwiLean.S0047.TwoRowFiniteInputs
import KiwiLean.S0047.FiniteTenPairing
import KiwiLean.S0047.CompactSmallCharSound
/-! A six-box seed, checked by ordinary kernel reduction: the signed
multiplicities of the (3,3) constituent in the (3,2,1) square are both one. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape
private def seed:YoungDiagram:=ofRowLens [3,2,1] (by decide)
private theorem seed_rows:seed.rowLens=[3,2,1]:=rowLens_ofRowLens_eq_self (by decide)
private theorem seed_card:seed.card=6:=by rw [←sum_rowLens_eq_card,seed_rows];decide
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 15000 in
private theorem numerators:∀p:Bool,quickRowNumerator 6 tenChar [3,2,1] [3,3] p=1440:=by decide +kernel

theorem six_both:Both (rowsShape [3,2,1]) (twoRow 6 3):=by
  rw [←seed_rows,rowsShape_rowLens]
  let a:=canonicalTableau seed seed_card
  let t:=canonicalTableau (twoRow 6 3) (twoRow_card (by decide:2*3≤6))
  have ev:RowEvaluatorCorrect 10 tenChar:=compactChar_correct 0
  intro p
  apply Occurs.from_one a t
  apply signedMultiplicity_pos_of_rowNumerator a t p tenChar (ev.genuine (by decide) a) (ev.genuine (by decide) t)
  rw [seed_rows,twoRow_rows (by decide:0<3) (by decide:2*3≤6),←quickRowNumerator_eq]
  exact (by have h:=numerators p;change 0<quickRowNumerator 6 tenChar [3,2,1] [3,3] p;omega)
#print axioms six_both
end
end KiwiLean.S0047.FiniteCore
