import KiwiLean.R412.SearchRailRead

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

variable {g : Adj X} {xs : List X} {tag : (P.shape.Points (X := X)) → P.shape.Palette} (a : P.run.oriented.Rails)
  (e : P.shape.Cells)

theorem rail_left :
    (P.shape.rowRuler g xs P.clues D tag e).left=(P.railRead a e).left := by
  change Sum.inr _ = P.run.oriented.port _
  exact (congrArg Sum.inr (P.orientedEnds e).1).trans (P.oriented_port _).symm

theorem rail_right :
    (P.shape.rowRuler g xs P.clues D tag e).right=(P.railRead a e).right := by
  change Sum.inr _ = P.run.oriented.port _
  exact (congrArg Sum.inr (P.orientedEnds e).2).trans (P.oriented_port _).symm

theorem rail_radial (hg : Represents g G) (ht : ∀ z,tag z=P.targetTag z) (x : (P.shape.Points (X := X))) :
    ((P.shape.rowRuler g xs P.clues D tag e).radial x : ℝ)=(P.railRead a e).ρ x :=
  P.orientedRuler hg ht e x

theorem rail_paired (hg : Represents g G) (ht : ∀ z,tag z=P.targetTag z) (x y : (P.shape.Points (X := X))) :
    (P.shape.rowRuler g xs P.clues D tag e).pair x y=true ↔ (P.railRead a e).paired.Adj x y := by
  change (_ && decide (_ ∧ _)) = true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr (P.represents_augmented hg x y) (and_congr (P.active_at ht e x) (P.active_at ht e y))

theorem rail_tied (hg : Represents g G) (ht : ∀ z,tag z=P.targetTag z) (x y : (P.shape.Points (X := X))) :
    (P.shape.rowRuler g xs P.clues D tag e).tie x y=true ↔ (P.railRead a e).tied x y :=
  P.tied_exact hg ht e x y

theorem rail_norm :
    ((P.shape.rowRuler g xs P.clues D tag e).norm:ℝ)=(P.railRead a e).norm := by
  change ((1000000*extent h : ℕ):ℝ)=1000000*(extent h:ℝ)
  norm_num


end Physical
end
end KiwiLean.R412.Routing.Diagram.Search
