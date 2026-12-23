import KiwiLean.R412.SearchRawDeck
import KiwiLean.R412.SearchInputWidth
import KiwiLean.R412.LPCounted

/-! Before accessing coins, every accepted guess can be tested for actual
LP feasibility. The source-list row order and printed array are used. The
number of row probes and the bit width of *every partial inner product* in
the test are together uniformly polynomial in the original graph size,
not just polynomial in a dimension/encoding parameter supplied by a user.
This does not charge the rest of the randomized procedure. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 3072
open scoped Classical
namespace KiwiLean.R412.Routing.Diagram.Search.Schema
open Adaptive Adaptive.ExactLP Adaptive.Rescale

structure GateShape (h : ℕ) where
  n : ℕ
  m : ℕ
  r : ℕ
  b : ℕ
  cols : m ≤ Schema.cols (4*h+1) n
  rows : r ≤ Schema.rows (4*h+1) n
  bits : b ≤ encodingCeiling h n

def GateShape.bill {h : ℕ} (a : GateShape h) :=
  testCount a.m a.r a.r a.b + dotBits a.m a.r a.b

theorem gatePolynomial (h : ℕ) : Growth (@GateShape.n h) GateShape.bill := by
  let n := @GateShape.n h
  have M : Growth n GateShape.m := ((dimensions_polynomial (4*h+1)).1.pull n).mono GateShape.cols
  have R : Growth n GateShape.r := ((dimensions_polynomial (4*h+1)).2.pull n).mono GateShape.rows
  have B : Growth n GateShape.b := ((encoding_polynomial h).pull n).mono GateShape.bits
  have H := Growth.rounds M R B
  have T := Growth.passes M R B
  have A : Growth n (fun v => matrixBits v.m v.r v.b) :=
    ((B.mul M.succ).mul R).add (Growth.slack M R B).succ |>.add ((B.add (Growth.const 2)).add M.succ)
  have gridH : Growth n (fun v => grid (v.m+1) (outerCount v.m v.r v.b)) :=
    ((Growth.const 8).mul H).mul M.succ.succ
  have Dn : Growth n (fun v => stepDen (v.m+1) (outerCount v.m v.r v.b)) :=
    ((Growth.const 16).mul gridH).mul gridH
  have W := A.add (H.mul Dn)
  exact (Growth.tests M R R B).add ((W.add W).add (M.succ.add ((Growth.const 1).add T.succ)))

end KiwiLean.R412.Routing.Diagram.Search.Schema

namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Adaptive.ExactLP Adaptive.Rescale Stretch.Cone.Run
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {h D : ℕ} {b : Shape h} {g : Adj X}
  {xs : List X} {c : b.Clues X} (w : b.PreparedRow g xs c D) (o : X) (hx : ∀ x, x ∈ xs)

/-- Source-sized chosen precision is computed even on an infeasible input. -/
def gateCheck := countedDecision (w.printedMatrix b.standardPrint hx o)
  (w.listing b.standardPrint hx).visit w.rawWidth

variable [Nonempty (TreeId (b := b) (X := X))]
theorem gate_exact {G : SimpleGraph X} (hg : Represents g G) (hc : G.Connected)
    (hn : 2 ≤ count (b := b) (X := X)) :
    let P := w.printedMatrix b.standardPrint hx o
    (w.gateCheck o hx).1 = true ↔ ∃ z, P.feasible z := by
  intro P
  let a := w.listing b.standardPrint hx
  have eq := w.printedMatrix_exact hg hc hx hn o
  have hs : P.bits w.rawWidth := by
    rw [show P=_ from eq]
    exact w.all_coefficients o a.column.toEmbedding
  have hbox : P.box := by rw [show P=_ from eq]; exact (w.scheme o).sheet.boxed _
  change (countedDecision P a.visit _).1 = true ↔ _
  rw [(countedDecision_spec a.full P _).1]
  exact decision_spec a.full hbox hs

/-- This covers bad and infeasible rows as well: there is no success, witness
or feasible-point hypothesis. `j` and `S` are arbitrary partial passes and
partial dot-product coordinate sets in the real rescaling loop. -/
theorem gate_charge (hD : D ≤ 4*Fintype.card X) (hg : ∃ G : SimpleGraph X, Represents g G ∧ G.Connected)
    (hn : 2 ≤ count (b := b) (X := X)) :
    ∃ a : Schema.GateShape h, a.n=Fintype.card X ∧ (w.gateCheck o hx).2≤a.bill ∧
      let P := w.printedMatrix b.standardPrint hx o
      let ls := (w.listing b.standardPrint hx).visit
      let B := w.rawWidth
      ∀ p ∈ execution P ls B, ∀ j ≤ innerCount w.numCols (Fintype.card w.Row) B,
        ∀ (i : ExactLP.Row w.Row w.numCols) (S : Finset (Fin (w.numCols+1))),
          let v := fun t => normalized (budget w.numCols (Fintype.card w.Row) B) (p t)
          let u := (run v (rows ls w.numCols) j).1
          Short a.bill (∑ k ∈ S, v i k * u k) := by
  obtain ⟨G,hg,hc⟩ := hg
  let P := w.printedMatrix b.standardPrint hx o
  let ls := w.listing b.standardPrint hx
  let B := w.rawWidth
  have dim := w.all_matrices o
  have card : w.numCols = (w.scheme o).sheet.size :=
    (Fintype.card_congr (Equiv.refl w.Column : w.Column ≃ (w.scheme o).sheet.Columns)).trans (w.scheme o).sheet.columns_card
  have height : Fintype.card w.Row = (w.scheme o).sheet.height w.numCols :=
    (Fintype.card_congr (Equiv.refl w.Row : w.Row ≃ (w.scheme o).sheet.Rows (m := w.numCols))).trans (w.scheme o).sheet.rows_card
  have dims := (height.trans (congrArg (w.scheme o).sheet.height card)).le.trans dim.2
  let a : Schema.GateShape h := ⟨Fintype.card X,w.numCols,Fintype.card w.Row,B,card.le.trans dim.1,dims,w.width_in_source o hD⟩
  have length : ls.visit.length=Fintype.card w.Row := (w.visit_length b.standardPrint hx o).trans height.symm
  have ct := (countedDecision_spec ls.full P B).2
  rw [length] at ct
  refine ⟨a,rfl,ct.trans (Nat.le_add_right ..),?_⟩
  intro Q list b' p hp j hj i S
  have bits : P.bits B := by
    rw [show P=_ from w.printedMatrix_exact hg hc hx hn o]
    exact w.all_coefficients o ls.column.toEmbedding
  exact (execution_bits bits ls.visit hp hj i S).mono (Nat.le_add_left ..)

#print axioms gate_exact
#print axioms gate_charge
#print axioms Schema.gatePolynomial
end
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
