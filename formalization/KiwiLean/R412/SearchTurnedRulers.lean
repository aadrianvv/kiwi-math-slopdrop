import KiwiLean.R412.SearchPhysicalRow

/-! # The row recovers the *oriented* ruler needed by the program
The start endpoint is a junction. When reversing an edge it is wrong to
subtract the old radial value from the edge span off the support: such a
point is clamped to the *new* start. Recompute the same three integer halo
distances with that start. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Stretch.Cone.Run
variable {h : ℕ} (b : Shape h) {X : Type} [Fintype X] [DecidableEq X]

def leafTurn (e : b.Cells) : Bool := decide (¬∃ f k : b.Cells, f ≠ k ∧
  (b.pieceSources f = b.pieceSources e ∨ b.pieceTargets f = b.pieceSources e) ∧
  (b.pieceSources k = b.pieceSources e ∨ b.pieceTargets k = b.pieceSources e))

def ruledFrom (e : b.Cells) := if b.leafTurn e then b.pieceTargets e else b.pieceSources e

def ruledTo (e : b.Cells) := if b.leafTurn e then b.pieceSources e else b.pieceTargets e

def ruledAt (g : Adj X) (c : b.Clues X) (r : ℕ) (col : b.Points (X := X) → b.Palette)
    (e : b.Cells) (z : b.Points (X := X)) : ℚ :=
  let a := Sum.inr (b.ruledFrom e)
  let v := Sum.inr (b.ruledTo e)
  let d := haloTable (b.augmented g c) (b.maskFrom col e) r a
  ((d a z : ℚ) + d a v - d v z)/2

end KiwiLean.R412.Routing.Diagram.Search.Shape

noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Physical
open Adaptive Markers Stretch.Cone.Run Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h)

abbrev board := Posts.graph P.diagram P.w P.short

private theorem decide_transport {p q : Prop} (a : Decidable p) (b : Decidable q)
    (h : p ↔ q) : @decide p a = @decide q b :=
  Bool.eq_iff_iff.mpr ((@decide_eq_true_iff p a).trans (h.trans (@decide_eq_true_iff q b).symm))

theorem flip_exact (e : P.shape.Cells) : P.shape.leafTurn e = P.board.turnAtLeaf e := by
  have hf (k : P.shape.Cells) := P.endpoints_read k
  unfold Shape.leafTurn turnAtLeaf
  apply decide_transport
  simp only [junction,meets,board,fun k => (hf k).1,fun k => (hf k).2]

theorem orientedEnds (e : P.shape.Cells) :
    P.shape.ruledFrom e = (P.board.turn P.board.turnAtLeaf).src e ∧
    P.shape.ruledTo e = (P.board.turn P.board.turnAtLeaf).dst e := by
  simp only [Shape.ruledFrom,Shape.ruledTo,P.flip_exact,P.endpoints_read,turn,true_and]

variable [Fintype X] [DecidableEq X]

theorem orientedRuler {g : Adj X} (hg : Represents g G)
    {col : P.shape.Points (X := X) → P.shape.Palette} (hc : ∀ z, col z = P.targetTag z)
    (e : P.shape.Cells) (z : P.shape.Points (X := X)) :
    (P.shape.ruledAt g P.clues (searchRadius h P.i D) col e z : ℝ) =
      (P.run.oriented.line e).ρ z := by
  let A := P.run.oriented.haloAxis e
  have left : A.left = Sum.inr (P.shape.ruledFrom e) := by
    change P.run.area.port _ = _
    rw [P.run.port,(P.orientedEnds e).1]
  have right : A.right = Sum.inr (P.shape.ruledTo e) := by
    change P.run.area.port _ = _
    rw [P.run.port,(P.orientedEnds e).2]
  have hs : (P.shape.maskFrom col e : Set _) = A.core := (P.mask_exact hc e).trans
    (P.run.area.reorient_core P.board.turnAtLeaf e).symm
  have hd := halo_computes (P.represents_augmented hg) A hs rfl
  rw [left] at hd
  change (_:ℝ) = Coarse.rho A.metric A.left A.right z
  rw [Shape.ruledAt,Coarse.rho,left,right]
  push_cast
  rw [hd,hd,hd]

#print axioms orientedRuler
end KiwiLean.R412.Routing.Diagram.Search.Physical
