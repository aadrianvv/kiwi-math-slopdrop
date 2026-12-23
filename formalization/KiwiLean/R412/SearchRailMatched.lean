import KiwiLean.R412.SearchRailFields
import KiwiLean.R412.SearchRailDecode
import KiwiLean.R412.SearchPlotBase

/-! # Rejecting invalid projection rows before constructing a ruler
Finite natural and rational comparisons, not hidden reals, determine whether
the input has the endpoint, gap, range, and adjacency properties required by
the LP. A true row recovers the *entire* ruler, including its paired graph and
the forced-zero relation. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 20000
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search
open Adaptive
noncomputable section
namespace Physical
open Stretch.Cone.Run Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h) [Fintype X] [DecidableEq X]

variable {g : Adj X} {xs : List X} {tag : P.shape.Points (X := X) → P.shape.Palette} (a : P.run.oriented.Rails)
  (e : P.shape.Cells)

/-- All the fields, including paired/tied and the ordered samples, have
already been specialized before invoking the dependent cast. -/
theorem read_row (hg : Represents g G) (ht : ∀ z,tag z=P.targetTag z)
    (n : P.shape.rowSteps g P.clues D tag e=a.steps e)
    (sites : ∀ j, (P.shape.rowRuler g xs P.clues D tag e).sites j =
      (P.railRead a e).site (j.cast (congrArg (·+1) n))) :
    (P.shape.rowRuler g xs P.clues D tag e).decode=some (Ruler.fromIndex n (P.railRead a e)) :=
  RulerRow.decode_named (P.shape.rowRuler g xs P.clues D tag e) (P.railRead a e) n (P.rail_left (g := g) (xs := xs) (tag := tag) a e) (P.rail_right (g := g) (xs := xs) (tag := tag) a e)
    (P.rail_radial (g := g) (xs := xs) (tag := tag) a e hg ht) sites (P.rail_paired (g := g) (xs := xs) (tag := tag) a e hg ht) (P.rail_tied (g := g) (xs := xs) (tag := tag) a e hg ht) (P.rail_norm (g := g) (xs := xs) (tag := tag) a e)

#print axioms read_row

end Physical
end
end KiwiLean.R412.Routing.Diagram.Search
