import KiwiLean.R398.KSHexRotate
import KiwiLean.R398.KSHexFan
import KiwiLean.R398.KSHexPlanar

/-!
# The cyclic through-star order for the actual finite model

Draw all three branches of an erased star, add their three initial
half-edges, and transport them by the conformal chart. The square
sweep compares the initial directions with the boundary angular
order. It applies also to walks touching the boundary many times.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular Metric Real Cardy Boundary
open scoped Classical
noncomputable section
open Fan

variable {V : Set Site} [Finite V] {D : Pointed V}

theorem order_of_branches {v : Vertex V} {m u : Fin 3 → Vertex V}
    (S : Star (graph V) v m) (G : ∀ i, MarkGeometry (graph V) u (m i))
    (inside : actual v ∈ tileRegion V)
    (rot : ∀ i, actual (m (i+1)) - actual v = SC.τ * (actual (m i) - actual v))
    {α : Fin 3 → ℝ} (pos : ∀ i, actual (u i) = D.edge (α i))
    (ab : α 0 < α 1) (bc : α 1 < α 2) (ca : α 2 < α 0+2*π)
    (ξ : LoopFibre (graph V) (namedMarks u (m 0))) {r : Fin 3 → Fin 3}
    (inj : Function.Injective r)
    (paths : ∀ i, ((graph V).selected (S.erase ξ.val)).Reachable (m i) (u (r i))) :
    ∃ s : Fin 3, ∀ i, r i=i+s := by
  have P (i : Fin 3) : JoinedIn (drawing (S.branch ξ.val i)) (actual (m i)) (actual (u (r i))) := by
    obtain ⟨p⟩ := paths i
    exact selected_joined p (S.branch_support ξ.val p)
  let q := fun i => shaft v (P i)
  let w := fun i => velocity D (actual v) (q i)
  apply Fan.cyclic (z := D.relative (actual v)) (w := w) ab bc ca inj
  · intro i
    exact velocity_leg D inside (shaft_cont (P i) v).continuousOn
      (fun t _ => shaft_ne (P i) (S.branch_off ξ.val i) t) (shaft_inside (P i) (S.joins i))
      ((shaft_finish (P i) v).trans (pos _))
  · intro i j ne
    exact velocity_apart D (shaft_inside (P i) (S.joins i))
      (shaft_inside (P j) (S.joins j))
      (shaft_apart (P i) (P j) (S.joins i) (S.joins j)
        (S.branch_root ξ.val i) (S.branch_root ξ.val j) (S.branch_off ξ.val i)
        (S.branch_off ξ.val j) (S.branches_disjoint G ξ inj paths ne))
  intro i
  unfold w q
  rw [velocity_start,velocity_start,shaft_early _ _ (by norm_num : (0:ℝ) ≤ 1/2),
    shaft_early _ _ (by norm_num : (0:ℝ) ≤ 1/2),rot]
  ring

theorem Anchors.Positioned.through {z : Triple} {A : Anchors V}
    (pos : A.Positioned D z) (wide : SC.Wide z) : A.PlanarThrough := by
  intro t full live m S ξ r inj paths
  let G (i : Fin 3) := A.geometry (A.good_of_interior (full (ccw i)).1 (full (ccw i)).2)
  have inside : actual (left (half (live 0) t.2)) ∈ tileRegion V := by
    rw [actual_center]
    exact full.hub_inside
  have ang (i) : actual (A.vertex i) = D.edge (angles z i) :=
    (actual_middle (A.active i)).trans (pos i)
  apply order_of_branches S G inside (actual_rotate live) ang _ _ _ ξ inj paths
  · change 0 < z 0
    linarith only [wide.start]
  · change z 0 < z 1
    linarith only [wide.next]
  change z 1 < 0 + 2*π
  linarith only [wide.last,wide.endpt]

theorem through_order : SC.ThroughOrder :=
  by
    intro V fin dom D z A pos w
    exact pos.through w

theorem marked_of_boundary (sides : SC.BoundaryPairs) (fourth : SC.FourthPair) :
    MarkedCardy := SC.marked_of_planar through_order sides fourth

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
