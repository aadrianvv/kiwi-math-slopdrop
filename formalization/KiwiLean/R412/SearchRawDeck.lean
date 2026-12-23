import KiwiLean.R412.SearchProgramPages
import KiwiLean.R412.SearchPrintedLP
import KiwiLean.R412.SearchRawOutput
import KiwiLean.R412.SearchRawClockTable
import KiwiLean.R412.ForestPrecision
import KiwiLean.R412.GuessCode

/-! A single source-row/finite-host decoder now gives the actual finite-tape
program, not a row-dependent existential choice of Code. Any invalid or
empty row can be rejected. Semantic success of one of these exact printed
programs and a time bound for executing the entire collection remain
separate theorem obligations. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 3072
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search
open Adaptive Stretch.Cone.Run Perturbation Perturbation.Exact Spread
variable {X V₀ E₀ : Type} {h : ℕ} {H₀ : Diagram V₀ E₀} [Fintype X] [DecidableEq X]

namespace Shape
variable {b : Shape h}
namespace PreparedRow
variable {g : Adj X} {xs : List X} {c : b.Clues X} {D : ℕ} (w : b.PreparedRow g xs c D)

def rawWidth :=
  let z := count (b := b) (X := X)
  let B := directions h
  let K := 10^14*(B+1)^8*(extent h)^2*Stretch.allowance 55296 3 z*stepD (b := b) (D := D)
  Tests.blockBits (Nat.clog 2 (K+(B+1)+ScaleTable.base z B*z^2+Fintype.card (TreeId (b := b) (X := X))+Fintype.card w.Label))

theorem rawWidth_exact (o : X) : w.rawWidth = Tests.blockBits (w.scheme o).enc := rfl

def toCode (p : Placement H₀ b) (scr : b.Script) [Nonempty b.Cells] (o : X) (hx : ∀ x,x ∈ xs) : Code X H₀ where
  X := b.Points (X := X)
  E := b.Cells
  Y := p.Y
  Z := p.Fresh
  I := w.Label
  A := Pick scr
  Λ := Test (X := X) scr
  L := b.RawRays
  ι := w.Row
  j := ScaleTable.depth (count (b := b) (X := X)) (directions h)
  l := levels (count (b := b) (X := X))
  w := Nat.clog 2 (4*(count (b := b) (X := X))^2)
  N := levelCount (b := b) (X := X)
  m := w.numCols
  n := b.rowSteps g c D w.tag
  split := p.split
  flip := p.flip
  diagram := p.split.diagram.turn p.flip
  agrees := rfl
  vertex := p.onSource
  includeV := Sum.inl ∘ Sum.inl
  print := w.renderPlan scr p b.standardWords.edges (rowBank (b := b) (g := g) (c := c) (xs := xs) o).source.1
  chart := w.renderMenu scr
  scales := w.rawTables b.standardWords (Route.candidates b.RawRays) o (w.listing b.standardPrint hx).column.toEmbedding
  problem := w.printedMatrix b.standardPrint hx o
  order := (w.listing b.standardPrint hx).visit
  bits := w.rawWidth
  base := Sum.inl o
  aux := ((b.points xs).filter extra).toFinset
  legal := w.menu_legal scr
  listed := b.points_complete hx
  start := ScaleTable.depth_pos (directions h) (Fintype.card_pos_iff.mpr ⟨Sum.inl o⟩)
  enough := ScaleTable.cardinal _
end PreparedRow
end Shape

def program (g : Adj X) (o : X) (xs : List X) (all : ∀ x,x ∈ xs) (i : Input h X) : Option (Code X H₀) := do
  let p ← placementBook H₀ i.1.2.1
  if e : Nonempty i.1.2.1.Cells then
    let _ := e
    match i.1.2.1.prepareRow g xs i.1.2.2 i.1.1.val with
    | none => none
    | some w => some (w.toCode p i.2 o all)
  else none

#print axioms Shape.PreparedRow.rawWidth_exact
end KiwiLean.R412.Routing.Diagram.Search
