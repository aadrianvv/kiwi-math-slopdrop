import KiwiLean.R412.SearchRulerCast
import KiwiLean.R412.SectorScheme

/-! # Rejecting invalid projection rows before constructing a ruler
Finite natural and rational comparisons, not hidden reals, determine whether
the input has the endpoint, gap, range, and adjacency properties required by
the LP. A true row recovers the *entire* ruler, including its paired graph and
the forced-zero relation. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 130000
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search
open Adaptive
noncomputable section
namespace Physical
open Stretch.Cone.Run Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h) [Fintype X] [DecidableEq X]

private theorem cap_ge (h : ℕ) : (1:ℝ) ≤ 1000000*(extent h:ℝ) := by
  have hh : 0 < extent h := by unfold extent; positivity
  exact_mod_cast (show 1 ≤ 1000000*extent h by omega)

/-- This descriptor does not involve the plotting forest, source root,
LP scheme, or point-label Fintype of that scheme. -/
def railRead (a : P.run.oriented.Rails) (e : P.shape.Cells) :
    Ruler (P.shape.Points (X := X)) (a.steps e) (distanceUnit h P.shape.level.val D : ℝ) :=
  (a.sites e).ruler (P.run.oriented.paired e) (P.run.oriented.tied e) (cap_ge h)


end Physical
end
end KiwiLean.R412.Routing.Diagram.Search
