import KiwiLean.R412.SearchTurnedRulers
import KiwiLean.R412.SectorRails

/-! # The recorded BFS parent order fixes the calibrated halo rails
This deliberately avoids the old alternative `HaloObservableTrace.parent` name,
which collides with the tree-forest initializer. No arbitrary tie-breaking
chosen with the hidden interpolation is used when reading the sample sites.
-/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.Recovery
open Stretch.Cone.Run
variable {X : Type*} [Fintype X] [DecidableEq X]

def pathVertex (g : Adj X) (xs : List X) (dest : X) : ℕ → X → X
  | 0, x => x
  | t+1, x => pathVertex g xs dest t ((predecessor (distances g) g xs dest x).1.getD x)

theorem path_exact {G : SimpleGraph X} {g : Adj X} (hg : Represents g G) {xs : List X}
    (hl : ∀ x, x ∈ xs) {dest x : X} (reach : G.Reachable x dest) :
    ∃ p : G.Walk x dest, p.length = G.dist x dest ∧
      ∀ t ≤ p.length, p.getVert t = pathVertex g xs dest t x := by
  have hd : distances g = G.dist := funext fun _ => funext fun _ => hg.dist_eq _ _
  suffices H : ∀ n y, G.dist y dest = n → G.Reachable y dest →
      ∃ p : G.Walk y dest, p.length = n ∧ ∀ t ≤ p.length, p.getVert t = pathVertex g xs dest t y by
    exact H _ _ rfl reach
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy hr
    by_cases h : y = dest
    · subst y
      rw [SimpleGraph.dist_self] at hy
      subst n
      refine ⟨.nil,rfl,?_⟩
      intro t ht
      have he : t = 0 := by simpa using ht
      subst t
      rfl
    let z := (predecessor G.dist g xs dest y).1.getD y
    obtain ⟨ha,hs⟩ := predecessor_found dest hg hl hr h
    change G.Adj y z at ha
    change G.dist z dest + 1 = G.dist y dest at hs
    obtain ⟨p,hp,hv⟩ := ih (G.dist z dest) (by omega) z rfl (ha.symm.reachable.trans hr)
    refine ⟨p.cons ha,?_,?_⟩
    · change p.length+1 = n
      omega
    intro t ht
    cases t with
    | zero => rfl
    | succ k =>
      change k+1 ≤ p.length+1 at ht
      change p.getVert k = pathVertex g xs dest k _
      rw [hd]
      exact hv k (by omega)

end KiwiLean.R412.Routing.Diagram.Search.Recovery

namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Adaptive Stretch.Cone.Run
variable {X : Type} [Fintype X] [DecidableEq X] {h : ℕ} (b : Shape h)

def routeGraph (g : Adj X) (c : b.Clues X) (r : ℕ) (tag : b.Points (X := X) → b.Palette)
    (e : b.Cells) := haloGraph (b.augmented g c) (b.maskFrom tag e) r

def routeLength (g : Adj X) (c : b.Clues X) (r : ℕ) (tag : b.Points (X := X) → b.Palette)
    (e : b.Cells) := rank (b.routeGraph g c r tag e) (.inr (b.ruledTo e)) (.inr (b.ruledFrom e))

def routeAt (g : Adj X) (xs : List X) (c : b.Clues X) (r : ℕ) (tag : b.Points (X := X) → b.Palette)
    (e : b.Cells) (n : ℕ) := Recovery.pathVertex (b.routeGraph g c r tag e) (b.points xs)
    (.inr (b.ruledTo e)) n (.inr (b.ruledFrom e))

/-- Actual sampled index, including the final point when length is not a
multiple of 32D. Natural indices avoid proof-dependent output types. -/
def siteAt (g : Adj X) (xs : List X) (c : b.Clues X) (r D : ℕ)
    (tag : b.Points (X := X) → b.Palette) (e : b.Cells) (j : ℕ) :=
  let m := b.routeLength g c r tag e
  b.routeAt g xs c r tag e
    (if j = ProjectionAxis.intervals D m then m else j*(32*D))

end KiwiLean.R412.Routing.Diagram.Search.Shape

noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Physical
open Adaptive Stretch.Cone.Run Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h) [Fintype X] [DecidableEq X]

/-- One complete actual system of calibrated geodesics, with every coordinate
identified with the finite program that scans the input graph. Distances of
unreachable pairs cannot create spurious routes on a valid input. -/
theorem observableRails {g : Adj X} (hg : Represents g G) {xs : List X} (hx : ∀ x, x ∈ xs)
    {col : P.shape.Points (X := X) → P.shape.Palette} (hc : ∀ z, col z = P.targetTag z) :
    let r := searchRadius h P.i D
    ∃ a : P.run.oriented.Rails, ∀ e,
      (a.route e).length = P.shape.routeLength g P.clues r col e ∧
      ∀ n ≤ (a.route e).length,
        (a.route e).getVert n = P.shape.routeAt g xs P.clues r col e n := by
  intro r
  let T := P.run.oriented
  let A := T.haloAxis
  have ha (e) : (A e).left = Sum.inr (P.shape.ruledFrom e) := by
    change P.run.area.port _ = _
    rw [P.run.port,(P.orientedEnds e).1]
  have hb (e) : (A e).right = Sum.inr (P.shape.ruledTo e) := by
    change P.run.area.port _ = _
    rw [P.run.port,(P.orientedEnds e).2]
  have hcore (e) : (P.shape.maskFrom col e : Set _) = (A e).core := (P.mask_exact hc e).trans
    (P.run.area.reorient_core P.board.turnAtLeaf e).symm
  have valid (e) : Represents (P.shape.routeGraph g P.clues r col e) (A e).tube := by
    have H := halo_represents (P.represents_augmented hg) (P.shape.maskFrom col e) r
    rw [hcore] at H
    exact H
  have reaches (e) : (A e).tube.Reachable (A e).left (A e).right :=
    ((A e).reach _ (A e).start).symm.trans ((A e).reach _ (A e).stop)
  choose p hp hv using fun e => Recovery.path_exact (valid e) (P.shape.points_complete hx) (reaches e)
  let t : T.Rails := {
    route := p
    shortest := fun e => by
      change ((p e).length : ℝ) = (T.line e).ρ (A e).right
      rw [hp e]
      exact ((A e).dist_eq (A e).start (A e).stop).symm.trans (T.line e).stop.symm }
  refine ⟨t,fun e => ⟨?_,?_⟩⟩
  · change (p e).length = _
    rw [Shape.routeLength,← ha,← hb,(valid e).dist_eq,hp]
  · intro n hn
    unfold Shape.routeAt
    rw [← ha,← hb]
    exact hv e n hn

/-- All sample sites (not just some calibrated geodesics) are determined by
the accepted row's naked graph and its canonical BFS parent order. -/
theorem observableSites {g : Adj X} (hg : Represents g G) {xs : List X} (hx : ∀ x, x ∈ xs)
    {col : P.shape.Points (X := X) → P.shape.Palette} (hc : ∀ z, col z = P.targetTag z) :
    let r := searchRadius h P.i D
    ∃ a : P.run.oriented.Rails, ∀ e,
      (a.walk e).length = P.shape.routeLength g P.clues r col e ∧
      ∀ j : Fin (a.steps e+1),
        (a.sites e).atSite j = P.shape.siteAt g xs P.clues r (distanceUnit h P.i D) col e j.val := by
  intro r
  obtain ⟨a,hs⟩ := P.observableRails hg hx hc
  refine ⟨a,fun e => ?_⟩
  have hw : (a.walk e).length = (a.route e).length :=
    SimpleGraph.Walk.length_mapLe ..
  have hl := hw.trans (hs e).1
  refine ⟨hl,fun j => ?_⟩
  let k := ProjectionAxis.checkpoint (distanceUnit h P.i D) (a.walk e).length j
  have hk : k ≤ (a.route e).length := (ProjectionAxis.checkpoint_le j).trans_eq hw
  change (a.walk e).getVert k = _
  calc
    _ = (a.route e).getVert k := by
      simp only [Terrain.Rails.walk,SimpleGraph.Walk.mapLe,SimpleGraph.Walk.getVert_map]
      rfl
    _ = P.shape.routeAt g xs P.clues r col e k := (hs e).2 k hk
    _ = _ := by simp only [k,ProjectionAxis.checkpoint,Shape.siteAt,hl,r]

#print axioms observableSites
#print axioms observableRails
end KiwiLean.R412.Routing.Diagram.Search.Physical
