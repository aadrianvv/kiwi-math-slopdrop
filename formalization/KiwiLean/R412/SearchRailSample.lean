import KiwiLean.R412.SearchRailMatched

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

variable {g : Adj X} {xs : List X} {tag : P.shape.Points (X := X) → P.shape.Palette}
  (a : P.run.oriented.Rails) (e : P.shape.Cells)

theorem steps_agree
    (hs : (a.walk e).length=P.shape.routeLength g P.clues (searchRadius h P.i D) tag e) :
    P.shape.rowSteps g P.clues D tag e=a.steps e :=
  congrArg (ProjectionAxis.intervals (distanceUnit h P.i D)) hs.symm

private theorem same_table_index {Z : Type} {n m : ℕ} (u : Fin (n+1) → Z)
    (v : Fin (m+1) → Z) (z : Fin (m+1) → Z) (raw : ℕ → Z) (q : n=m)
    (hu : ∀ i,u i=raw i.val) (hv : ∀ i,v i=z i) (hz : ∀ i,z i=raw i.val) (i : Fin (n+1)) :
    u i=v (i.cast (congrArg (·+1) q)) := by
  cases q
  exact (hu i).trans ((hz i).symm.trans (hv i).symm)

private theorem raw_anchor_projection (j : Fin (P.shape.rowSteps g P.clues D tag e+1)) :
    (P.shape.rowRuler g xs P.clues D tag e).sites j =
      P.shape.siteAt g xs P.clues (searchRadius h P.i D) (distanceUnit h P.i D) tag e j.val := rfl

omit [Fintype X] [DecidableEq X] in
private theorem physical_anchor_projection (j : Fin (a.steps e+1)) :
    (P.railRead a e).site j=(a.sites e).atSite j := rfl

theorem samples_agree (n : P.shape.rowSteps g P.clues D tag e=a.steps e)
    (hs : ∀ j : Fin (a.steps e+1), (a.sites e).atSite j =
      P.shape.siteAt g xs P.clues (searchRadius h P.i D) (distanceUnit h P.i D) tag e j.val)
    (j : Fin (P.shape.rowSteps g P.clues D tag e+1)) :
    (P.shape.rowRuler g xs P.clues D tag e).sites j=(P.railRead a e).site (j.cast (congrArg (·+1) n)) :=
  same_table_index (P.shape.rowRuler g xs P.clues D tag e).sites (P.railRead a e).site (a.sites e).atSite
    (P.shape.siteAt g xs P.clues (searchRadius h P.i D) (distanceUnit h P.i D) tag e) n
    (P.raw_anchor_projection (g := g) (xs := xs) (tag := tag) e) (P.physical_anchor_projection a e) hs j

theorem trace_agrees (hg : Represents g G) (ht : ∀ z,tag z=P.targetTag z)
    (hs : (a.walk e).length=P.shape.routeLength g P.clues (searchRadius h P.i D) tag e)
    (hp : ∀ j : Fin (a.steps e+1), (a.sites e).atSite j =
      P.shape.siteAt g xs P.clues (searchRadius h P.i D) (distanceUnit h P.i D) tag e j.val) :
    ∃ n : P.shape.rowSteps g P.clues D tag e=a.steps e,
      (P.shape.rowRuler g xs P.clues D tag e).decode=some (Ruler.fromIndex n (P.railRead a e)) := by
  let n := P.steps_agree (g := g) (tag := tag) a e hs
  exact ⟨n,P.read_row (g := g) (xs := xs) (tag := tag) a e hg ht n (P.samples_agree a e n hp)⟩

#print axioms trace_agrees

end Physical
end
end KiwiLean.R412.Routing.Diagram.Search
