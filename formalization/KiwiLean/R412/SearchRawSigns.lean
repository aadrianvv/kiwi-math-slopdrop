import KiwiLean.R412.SearchTurnedRulers
import KiwiLean.R412.SectorTie

/-! # The LP's projection, pair and zero-pair tables read only finite row data
The host-side cut is evaluated over Boolean labels of the bounded, already
numbered host vertices. This is a fixed-host lookup, not an enumeration
of any source-dependent subset. Signal tests use the exact half-integer
observable ruler, never inaccessible physical coordinates.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 1000000
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Adaptive
variable {h : ℕ} (b : Shape h)

def active (c : b.Palette) (e : b.Cells) : Prop :=
  b.pegTag (b.ruledFrom e)=c ∨ b.pegTag (b.ruledTo e)=c
instance (c : b.Palette) (e : b.Cells) : Decidable (b.active c e) := by
  unfold active; infer_instance

/-- All Boolean stable labels of the finite host agree between the start
and x iff deleting this edge leaves x on its starting side. -/
def cutBit (c : b.Palette) (e : b.Cells) (v : b.Nodes) : Bool :=
  !decide (∀ p : b.Nodes → Bool,
    (∀ k : b.Cells, k ≠ e → b.active c k → p (b.ruledFrom k) = p (b.ruledTo k)) →
      p (b.ruledFrom e) = p v)

def cutFoot (c : b.Palette) (e : b.Cells) (v : b.Nodes) :=
  if b.cutBit c e v then b.ruledTo e else b.ruledFrom e

def localEnd (e : b.Cells) (v : b.Nodes) :=
  if b.active (b.pegTag v) e then b.cutFoot (b.pegTag v) e v else b.ruledFrom e

def ownedEnd (c : b.Palette) (e : b.Cells) :=
  if b.pegTag (b.ruledFrom e) = c then b.ruledFrom e else b.ruledTo e

def rawLong : b.Cells → Bool | .inl _ => false | .inr _ => true

variable {X : Type} [Fintype X] [DecidableEq X]

def localProject (e : b.Cells) : b.Points (X := X) → b.Points (X := X)
  | .inl x => .inl x
  | .inr v => .inr (b.localEnd e v)

def localSignal (D : ℕ) (tag : b.Points (X := X) → b.Palette)
    (raw : b.Cells → b.Points (X := X) → ℚ) (e : b.Cells) (z : b.Points (X := X)) : Bool :=
  decide (10*(D:ℚ) < |raw e z - raw e (.inr (b.ownedEnd (tag z) e))|)

def localRigid (D : ℕ) (tag : b.Points (X := X) → b.Palette)
    (raw : b.Cells → b.Points (X := X) → ℚ) (e : b.Cells) (z : b.Points (X := X))
    (v : b.Nodes) : Bool := decide (
  (∃ u, Sum.inr u = z ∧ b.localEnd e u = v) ∨
    ∃ f, b.rawLong f = true ∧ f ≠ e ∧ b.active (tag z) e ∧ b.active (tag z) f ∧
      b.localSignal D tag raw f z = true ∧ b.localEnd e (b.ownedEnd (tag z) f) = v)

def localTied (D : ℕ) (tag : b.Points (X := X) → b.Palette)
    (raw : b.Cells → b.Points (X := X) → ℚ) (e : b.Cells) (x y : b.Points (X := X)) : Bool :=
  decide (∃ v, b.localRigid D tag raw e x v = true ∧ b.localRigid D tag raw e y v = true)

end KiwiLean.R412.Routing.Diagram.Search.Shape

noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Physical
open Adaptive Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h)
abbrev shapeTree := P.board.turn P.board.turnAtLeaf

theorem node_tag (v : P.shape.Nodes) :
    P.colourName (P.run.oriented.sectors.tag v) = P.shape.pegTag v := P.pegName v

theorem active_exact (c : Posts.Palette P.diagram P.short) (e : P.shape.Cells) :
    P.shape.active (P.colourName c) e ↔ P.run.oriented.sectors.atNode c e := by
  change _ ↔ P.run.oriented.sectors.tag (P.shapeTree.src e) = c ∨
    P.run.oriented.sectors.tag (P.shapeTree.dst e) = c
  simp only [Shape.active,(P.orientedEnds e).1,(P.orientedEnds e).2,
    ←P.node_tag,P.colourName_inj.eq_iff]

theorem cut_exact (c : Posts.Palette P.diagram P.short) (e : P.shape.Cells) (v : P.shape.Nodes) :
    P.shape.cutBit (P.colourName c) e v = P.run.oriented.sectors.opposite c e v := by
  let L := P.run.oriented.sectors
  have hh : (∀ q : P.shape.Nodes → Bool,
    (∀ k : P.shape.Cells, k≠e → P.shape.active (P.colourName c) k →
      q (P.shape.ruledFrom k) = q (P.shape.ruledTo k)) → q (P.shape.ruledFrom e) = q v) ↔
      P.shapeTree.leftOf (L.star c) e v := by
    constructor
    · intro h Q hQ
      let q := fun u => @decide (Q u) (Classical.propDecidable _)
      have qt (u) : q u = true ↔ Q u := @decide_eq_true_iff _ (Classical.propDecidable _)
      have hs := h q (fun k hne hk => by
        have hi := hQ k (by
          simp only [Finset.mem_erase]
          exact ⟨hne,L.mem_star.mpr ((P.active_exact c k).mp hk)⟩)
        rw [(P.orientedEnds k).1,(P.orientedEnds k).2]
        exact Bool.eq_iff_iff.mpr ((qt _).trans (hi.trans (qt _).symm)))
      rw [(P.orientedEnds e).1] at hs
      exact (qt _).symm.trans ((show q (P.shapeTree.src e) = true ↔ q v = true by rw [hs]).trans (qt _))
    intro h q hs
    have H := h (fun u => q u = true) (fun k hk =>
      by
        simp only [Finset.mem_erase] at hk
        have i := hs k hk.1 ((P.active_exact c k).mpr (L.mem_star.mp hk.2))
        simpa only [(P.orientedEnds k).1,(P.orientedEnds k).2] using
        (show (q (P.shape.ruledFrom k) = true ↔ q (P.shape.ruledTo k) = true) by rw [i]))
    rw [(P.orientedEnds e).1]
    exact Bool.eq_iff_iff.mpr H
  unfold Shape.cutBit Sectors.opposite
  apply Bool.eq_iff_iff.mpr
  simpa only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_iff] using not_congr hh

theorem raw_port_end (e : P.shape.Cells) (v : P.shape.Nodes) :
    P.shape.localEnd e v = P.run.oriented.portEnd e v := by
  let c := P.run.oriented.sectors.tag v
  have hc : P.shape.pegTag v = P.colourName c := (P.node_tag v).symm
  unfold Shape.localEnd Terrain.portEnd
  split
  · next ha =>
      have hh := (P.active_exact c e).mp (hc ▸ ha)
      rw [ite_eq_left hh,Shape.cutFoot,hc,P.cut_exact,Sectors.foot]
      split
      · exact (P.orientedEnds e).2
      exact (P.orientedEnds e).1
  next ha =>
    have hh := mt (P.active_exact c e).mpr (hc ▸ ha)
    rw [ite_eq_right hh]
    exact (P.orientedEnds e).1

theorem owned_end (c : Posts.Palette P.diagram P.short) (e : P.shape.Cells) :
    P.shape.ownedEnd (P.colourName c) e = P.run.oriented.sectors.nearEnd c e := by
  have hh : P.shape.pegTag (P.shape.ruledFrom e) = P.colourName c ↔
      P.run.oriented.sectors.tag (P.shapeTree.src e) = c := by
    rw [←P.node_tag,(P.orientedEnds e).1,P.colourName_inj.eq_iff]
  unfold Shape.ownedEnd Sectors.nearEnd
  split
  · next ha => rw [ite_eq_left (hh.mp ha)]; exact (P.orientedEnds e).1
  next ha => rw [ite_eq_right (mt hh.mpr ha)]; exact (P.orientedEnds e).2

theorem long_exact (e : P.shape.Cells) :
    P.shape.rawLong e = true ↔ e ∉ Incisions.intact P.short := by
  cases e with
  | inl a => simp [Shape.rawLong,Incisions.mem_intact]
  | inr a => simp [Shape.rawLong,Incisions.intact]

theorem oriented_port (v : P.shape.Nodes) : P.run.oriented.port v = Sum.inr v :=
  congrFun P.run.port v

variable [Fintype X] [DecidableEq X] {g : Stretch.Cone.Run.Adj X}
  (hg : Stretch.Cone.Run.Represents g G)
  {col : P.shape.Points (X := X) → P.shape.Palette} (hc : ∀ z, col z = P.targetTag z)

include hg hc in
theorem signal_exact (e : P.shape.Cells) (z : P.shape.Points (X := X)) :
    P.shape.localSignal (distanceUnit h P.i D) col
      (P.shape.ruledAt g P.clues (searchRadius h P.i D) col) e z = true ↔
      P.run.oriented.signal e z := by
  have ht := hc z
  change col z = P.colourName (P.run.oriented.tag z) at ht
  have hport : P.run.oriented.port (P.run.oriented.sectors.nearEnd (P.run.oriented.tag z) e) =
      Sum.inr (P.shape.ownedEnd (col z) e) := by
    rw [P.oriented_port,ht,P.owned_end]
  rw [Shape.localSignal,decide_eq_true_eq,Terrain.signal,hport,
    ←P.orientedRuler hg hc e z,←P.orientedRuler hg hc e (.inr _)]
  norm_cast

omit [Fintype X] [DecidableEq X] in
include hc in
theorem active_at (e : P.shape.Cells) (z : P.shape.Points (X := X)) :
    P.shape.active (col z) e ↔ z ∈ P.run.oriented.core e := by
  rw [hc z]
  exact P.active_exact _ e

include hg hc in
theorem rigid_exact (e : P.shape.Cells) (z : P.shape.Points (X := X)) (v : P.shape.Nodes) :
    P.shape.localRigid (distanceUnit h P.i D) col
      (P.shape.ruledAt g P.clues (searchRadius h P.i D) col) e z v = true ↔
      P.run.oriented.rigid e z v := by
  have owns (f : P.shape.Cells) : P.shape.ownedEnd (col z) f =
      P.run.oriented.sectors.nearEnd (P.run.oriented.tag z) f := by
    rw [hc z]; exact P.owned_end _ f
  simp only [Shape.localRigid,decide_eq_true_eq,Terrain.rigid,P.oriented_port,P.raw_port_end,
    P.long_exact,P.active_at hc,P.signal_exact hg hc,owns]

include hg hc in
theorem tied_exact (e : P.shape.Cells) (x y : P.shape.Points (X := X)) :
    P.shape.localTied (distanceUnit h P.i D) col
      (P.shape.ruledAt g P.clues (searchRadius h P.i D) col) e x y = true ↔
      P.run.oriented.tied e x y := by
  simp only [Shape.localTied,decide_eq_true_eq,Terrain.tied,P.rigid_exact hg hc]

omit [Fintype X] [DecidableEq X] in
theorem project_exact (e : P.shape.Cells) (z : P.shape.Points (X := X)) :
    P.shape.localProject e z = P.run.oriented.project e z := by
  cases z with
  | inl x =>
    have hh : ¬P.run.oriented.auxiliary (.inl x) := by
      rw [P.run.aux_iff]
      simp
    rw [Terrain.project,dite_eq_right hh]
    rfl
  | inr v =>
    have hv : P.run.oriented.auxiliary (.inr v) := ⟨v,P.oriented_port v⟩
    have hu : hv.choose = v := Sum.inr_injective ((P.oriented_port hv.choose).symm.trans hv.choose_spec)
    rw [Terrain.project,dite_eq_left hv,hu,P.oriented_port]
    exact congrArg Sum.inr (P.raw_port_end e v)

#print axioms cut_exact
#print axioms tied_exact
#print axioms project_exact
end KiwiLean.R412.Routing.Diagram.Search.Physical
