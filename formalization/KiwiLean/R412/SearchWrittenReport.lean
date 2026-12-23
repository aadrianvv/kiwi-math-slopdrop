import KiwiLean.R412.SearchCanonicalReport
import KiwiLean.R412.SearchRawClockNumbers
import KiwiLean.R412.SearchRawDeck

/-! The report of the particular code printed by a prepared row, before any
paint or final grid bits.  None of its three (row, vertex, column) orders
are silently changed. Its results are transported, not recomputed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 120000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing
open Adaptive Adaptive.ExactLP Bump.Exact Perturbation Perturbation.Exact
namespace Diagram.Search.Shape.PreparedRow
open Bump Bump.Clock.ExactClock Stretch.Cone.Run Spread
variable {X : Type} [Fintype X] [DecidableEq X]
  {h D : ℕ} {b : Shape h} [Nonempty b.Cells] {g : Adj X} {xs : List X} {c : b.Clues X}
  (w : b.PreparedRow g xs c D) (scr : b.Script)
  (o : X) (hx : ∀ x,x ∈ xs) [Nonempty (TreeId (b := b) (X := X))]

omit [Nonempty b.Cells] [Nonempty (TreeId (b:=b) (X:=X))] in
theorem extra_models (x : b.Points (X:=X)) : extra x=true ↔ (w.scheme o).aux x := by
  change Sum.elim (fun _ : X => false) (fun _ : b.Nodes => true) x = true ↔
    Sum.elim (fun _ : X => False) (fun _ : b.Nodes => True) x
  cases x <;> simp

omit [Nonempty b.Cells] [Nonempty (TreeId (b:=b) (X:=X))] in
theorem feed_models (e : b.Cells) (x : b.Points (X:=X)) : (w.feed e x:ℝ)=((w.scheme o).ruler e).ρ x := rfl

def writtenReport {t : ℕ} (u : RandomClock.Tape (b.Points (X:=X)) (w.scheme o).M
    (w.scheme o).N w.numCols t) :=
  let L := w.listing b.standardPrint hx
  let Q := w.rawTables b.standardWords (Route.candidates b.RawRays) o L.column.toEmbedding
  let v : b.Points (X:=X) := Sum.inl o
  (w.renderMenu scr).generate Q (levels (count (b:=b) (X:=X))) (w.printedMatrix b.standardPrint hx o)
    L.visit w.rawWidth v (Scheme.Program.pos (w.scheme o) v) u

omit [Nonempty b.Cells] in
theorem writtenReport_eq {G : SimpleGraph X} (hg : Represents g G) (hc : G.Connected)
    (hn : 2 ≤ count (b := b) (X := X)) :
    let R := w.scheme o
    let L := w.listing b.standardPrint hx
    let v := Sum.inl o
    ∀ {t : ℕ} (u : RandomClock.Tape (b.Points (X:=X)) R.M R.N w.numCols t),
      w.writtenReport scr o hx u =
      (w.renderMenu scr).generate (R.listedTables L.column (b.points xs)) (levels (count (b:=b) (X:=X)))
        (R.sheet.matrix L.column.toEmbedding) L.visit (Tests.blockBits R.enc) v (Scheme.Program.pos R v) u := by
  intro R L v t u
  let Q := w.rawTables b.standardWords (Route.candidates b.RawRays) o L.column.toEmbedding
  have tab : Q=R.listedTables L.column (b.points xs) := w.rawTables_numbered hg hc hx hn o L.column.toEmbedding
  change (w.renderMenu scr).generate Q _ (w.printedMatrix b.standardPrint hx o) L.visit w.rawWidth v _ u = _
  exact congrArg₂ (fun t P => (w.renderMenu scr).generate t (levels (count (b:=b) (X:=X))) P
    L.visit (Tests.blockBits R.enc) v (Scheme.Program.pos R v) u) tab (w.printedMatrix_exact hg hc hx hn o)

variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {F : Interpolation (w.scheme o).graph Y} {T : Host Y b.Cells}

omit [Nonempty b.Cells] in
theorem written_report_explained {G : SimpleGraph X} (hg : Represents g G) (hc : G.Connected)
    (hn : 2 ≤ count (b := b) (X := X)) (C : (w.scheme o).Catalogue)
    (H : (w.scheme o).LocalTests) (M : (w.scheme o).sheet.Data F (w.scheme o).b)
    (U : (w.scheme o).sheet.Transport F T) :
    let R := w.scheme o
    let L := w.listing b.standardPrint hx
    ∀ {t : ℕ} (u : RandomClock.Tape (b.Points (X:=X)) R.M R.N w.numCols t)
      (s : Report (b.Points (X:=X)) b.Cells R.M w.numCols), w.writtenReport scr o hx u=some s →
      s.charge ≤ lpInspections w.numCols (Fintype.card w.Row) L.visit.length (Tests.blockBits R.enc)
        (cutBound R.N (count (b:=b) (X:=X))) ∧ ∃A:R.Trial,A.Explains (R.canonicalReport L.column s) := by
  intro R L t u s hs
  have hh := (w.writtenReport_eq scr o hx hg hc hn u).symm.trans hs
  exact R.listed_generated_report L.column C (w.renderMenu scr) H M U (Sum.inl o) (b.points xs)
    (b.points_complete hx) L.visit L.full extra (w.extra_models o) (w.feed_models o) rfl rfl
    (funext (w.mask_exact o hx)) u s hh

#print axioms writtenReport_eq
#print axioms written_report_explained
end Diagram.Search.Shape.PreparedRow
end KiwiLean.R412.Routing
