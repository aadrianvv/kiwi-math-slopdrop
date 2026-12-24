import KiwiLean.R412.SearchRawAtlas
import KiwiLean.R412.SearchRulerData
import KiwiLean.R412.ConeList
import KiwiLean.R412.ForestSheet

/-! # One common pre-LP scheme generator, independent of any optimum
The program first makes the tag table, then rejects invalid graphs, axis
tables, or atlas/plan checks. On success every source-dependent field of the
abstract Scheme is read from the same raw guessed data. The real-valued
Scheme view below is for semantics; the stored numerical tests use rationals.
The final equality of emitted LP arrays and picked/winning code is separate.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 850000
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Adaptive Stretch.Cone.Run Spread
variable {X : Type} [Fintype X] [DecidableEq X] {h : ℕ} (b : Shape h)

def graphChecks {Z : Type} (g : Adj Z) := (∀ x y, g x y = true → g y x = true) ∧ (∀ x, g x x=false)
instance {Z : Type} [Fintype Z] (g : Adj Z) : Decidable (graphChecks g) := by
  unfold graphChecks; infer_instance

def rawGraph {Z : Type} (g : Adj Z) (v : graphChecks g) : SimpleGraph Z where
  Adj x y := g x y=true
  symm := ⟨v.1⟩
  loopless := ⟨fun x hx => Bool.false_ne_true ((v.2 x).symm.trans hx)⟩

def rowChecks (g : Adj X) (xs : List X) (c : b.Clues X) (D : ℕ)
    (tag : b.Points (X := X) → b.Palette) : Prop :=
  graphChecks (b.augmented g c) ∧ b.PlanChecks tag ∧
    ∀ e, (b.rowRuler g xs c D tag e).Valid

instance (g : Adj X) (xs : List X) (c : b.Clues X) (D : ℕ)
    (tag : b.Points (X := X) → b.Palette) : Decidable (b.rowChecks g xs c D tag) := by
  unfold rowChecks; infer_instance

structure PreparedRow (g : Adj X) (xs : List X) (c : b.Clues X) (D : ℕ) where
  output : b.Points (X := X) → b.Palette × ℕ
  ok : b.rowChecks g xs c D (fun z => (output z).1)

def prepareRow (g : Adj X) (xs : List X) (c : b.Clues X) (D : ℕ) :
    Option (b.PreparedRow g xs c D) := do
  let t ← b.colourTable g xs c D
  if p : b.rowChecks g xs c D (fun z => (t z).1) then return ⟨t,p⟩ else none

namespace PreparedRow
variable {b} {g : Adj X} {xs : List X} {c : b.Clues X} {D : ℕ} (w : b.PreparedRow g xs c D)
abbrev tag (x : b.Points (X := X)) := (w.output x).1
abbrev Pins := Σ e, Fin (b.rowSteps g c D w.tag e+1)

noncomputable def scheme (o : X) :
    Scheme (b.Points (X := X)) w.Pins (Fin ((Fintype.card (b.Points (X := X)))^2)) b.Palette b.RawRays b.Cells where
  graph := rawGraph (b.augmented g c) w.ok.1
  atlas := b.makeAtlas w.tag w.ok.2.1
  plan := b.makePlan w.tag w.ok.2.1
  anchor j := (b.rowRuler g xs c D w.tag j.1).sites j.2
  trees i := (member (forest (b.augmented g c) (b.points xs) (Sum.inl o)) i.val).graph
  b := directions h
  Δ := extent h
  D := distanceUnit h b.level.val D
  W := Stretch.allowance 55296 3 (Fintype.card (b.Points (X := X)))
  steps := b.rowSteps g c D w.tag
  ruler e := (b.rowRuler g xs c D w.tag e).ruler (w.ok.2.2 e)
  support := b.maskFrom w.tag
  aux := Sum.elim (fun _ => False) (fun _ => True)

end PreparedRow
end KiwiLean.R412.Routing.Diagram.Search.Shape

