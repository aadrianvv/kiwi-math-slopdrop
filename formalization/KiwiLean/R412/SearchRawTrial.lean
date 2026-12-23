import KiwiLean.R412.SearchNumberedTrial
import KiwiLean.R412.SearchRawClockNumbers
import KiwiLean.R412.SearchRawDeck

/-! A genuinely executed LP/clock stage on a prepared row, before packing
the rest of the output data into the dependent `Code` structure. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 150000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Bump.Exact.RandomClock
/-- Uniform failure mass and expected trials, stated before specializing
the tape alphabet. This pins its concrete finite product enumeration. -/
def TwoTrials {X Y : Type} [Fintype X] [DecidableEq X] (M N m t : ℕ)
    (f : Tape X M N m t → Option Y) : Prop :=
  2*PrivateGrid.mass (fun u => f u=none) ≤ Fintype.card (Tape X M N m t) ∧
    ∃ e : ℝ, HasSum (PrivateGrid.rejectPrefix (fun u => f u=none)) e ∧ e ≤ 2
end KiwiLean.R412.Bump.Exact.RandomClock

namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Bump Bump.Exact Stretch.Cone.Run Spread
variable {X : Type} [Fintype X] [DecidableEq X] {h D : ℕ} {b : Shape h} {g : Adj X}
  {xs : List X} {c : b.Clues X} (w : b.PreparedRow g xs c D) (o : X) (hx : ∀ x,x ∈ xs)
  [Nonempty (TreeId (b := b) (X := X))]

def writtenStage (t : ℕ) :=
  let L := w.listing b.standardPrint hx
  let Q := w.rawTables b.standardWords (Route.candidates b.RawRays) o L.column.toEmbedding
  let x : b.Points (X := X) := Sum.inl o
  RandomClock.solve (w.printedMatrix b.standardPrint hx o) L.visit w.rawWidth Q.coor Q.vertices
    (Q.kit (w.scheme o).M) x (Scheme.Program.pos (w.scheme o) x) t

theorem writtenStage_eq {G : SimpleGraph X} (hg : Represents g G) (hc : G.Connected)
    (hn : 2 ≤ count (b := b) (X := X)) (t : ℕ) :
    let R := w.scheme o
    let L := w.listing b.standardPrint hx
    let T := R.listedTables L.column (b.points xs)
    w.writtenStage o hx t=
      RandomClock.solve (R.sheet.matrix L.column.toEmbedding) L.visit (Tests.blockBits R.enc)
        (R.sheet.coor L.column.toEmbedding) (b.points xs) (T.kit R.M) (Sum.inl o)
        (Scheme.Program.pos R (Sum.inl o)) t := by
  intro R L T
  let Q := w.rawTables b.standardWords (Route.candidates b.RawRays) o L.column.toEmbedding
  have tab : Q=T := w.rawTables_numbered hg hc hx hn o L.column.toEmbedding
  unfold writtenStage
  dsimp only
  rw [w.printedMatrix_exact hg hc hx hn o,w.rawWidth_exact]
  change RandomClock.solve _ _ _ Q.coor Q.vertices (Q.kit R.M) _ _ _ = _
  rw [tab]
  rfl

variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Interpolation (w.scheme o).graph Y} {T : Host Y b.Cells}

theorem written_success {G : SimpleGraph X} (hg : Represents g G) (hc : G.Connected)
    (hn : 2 ≤ count (b := b) (X := X)) (H : (w.scheme o).LocalTests)
    (M : (w.scheme o).sheet.Data F (w.scheme o).b) (U : (w.scheme o).sheet.Transport F T) :
    let R := w.scheme o
    let t := RandomClock.attempts (Fintype.card (b.Points (X := X))) R.M R.N w.numCols
    RandomClock.TwoTrials (X := b.Points (X := X)) R.M R.N w.numCols t (w.writtenStage o hx t) := by
  intro R t
  rw [w.writtenStage_eq o hx hg hc hn t]
  let L := w.listing b.standardPrint hx
  exact R.listed_trials L.column H M U (Sum.inl o) (b.points xs) (b.points_complete hx) L.visit L.full

#print axioms writtenStage_eq
#print axioms written_success
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
