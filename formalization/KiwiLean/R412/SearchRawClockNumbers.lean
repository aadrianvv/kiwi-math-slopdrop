import KiwiLean.R412.SearchRawClockTable

/-! Print arbitrary coordinate numbers without transporting the geometric
model through type-level equalities for matrix dimension. Only the two
coordinate-address components change; every angular and route entry stays
literally the same. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Bump.Exact.Tables
open Adaptive
variable {X I L E : Type*} {N m k : ℕ} {n : E → ℕ}
def addresses (t : Tables X I L E N m n) (d : Coordinates X k)
    (a : Fin (N+1) → ∀ e,RulerIndex X I (n e) → Fin k) : Tables X I L E N k n where
  coor := d
  vertices := t.vertices
  labels := t.labels
  K := t.K
  b := t.b
  scale := t.scale
  support := t.support
  board := t.board
  left := t.left
  site := t.site
  norm := t.norm
  columns := a
end KiwiLean.R412.Bump.Exact.Tables

noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Bump.Exact Perturbation Stretch.Cone.Run Spread
variable {X : Type} [Fintype X] [DecidableEq X] {h D : ℕ} {b : Shape h} {g : Adj X}
  {xs : List X} {c : b.Clues X} (w : b.PreparedRow g xs c D)
  [Nonempty (TreeId (b := b) (X := X))]
theorem rawTables_numbered {G : SimpleGraph X} (hg : Represents g G) (hc : G.Connected)
    (hx : ∀ x,x ∈ xs) (hn : 2 ≤ count (b := b) (X := X)) (o : X) {m : ℕ}
    (J : (w.scheme o).sheet.Columns ↪ Fin m) :
    let A := w.scheme o
    w.rawTables b.standardWords (Route.candidates b.RawRays) o J =
      {A.tables.addresses (A.sheet.coor J) (A.sheet.axes J) with vertices := b.points xs} := by
  intro A
  have h := w.rawTables_exact hg hc hx hn o A.sheet.indices
  exact congrArg (fun t => t.addresses (A.sheet.coor J) (A.sheet.axes J)) h
#print axioms rawTables_numbered
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
