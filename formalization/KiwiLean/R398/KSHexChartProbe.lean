import KiwiLean.R398.KSHexInteriorProbe

/-!
# A confined chart probe

Lift the intersection of two closed disks before taking the tile
shadow. This works even when the probe ends exactly on an exposed
boundary midpoint. Every touching interior site is at most three
tile diameters away from its witness on the lifted continuum.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular Metric Real Cardy Boundary
open scoped Classical
noncomputable section
open Filter

variable {V S : Set Site} {p q : Site} {m n : Mid}
variable {D : Pointed V} {t h : ℝ}

theorem eventually_fine :
    ∀ᶠ m : ℝ in atTop, tileConstant*m^(-holder) ≤ m^(-Crosscut.exponent) ∧
      tileConstant*m^(-holder) ≤ 1/1000 := by
  filter_upwards [SC.eventually_ratio (C := tileConstant)
    (by norm_num [holder,Crosscut.exponent] : -holder < -Crosscut.exponent),
    SC.eventually_ratio (C := 1000*tileConstant) (neg_lt_zero.mpr holder_pos)] with x le cmp
  rw [rpow_zero] at cmp
  exact ⟨le,by linarith only [cmp]⟩

theorem Touches.projected {K : Set ℂ} {v : Vertex V} (tch : Touches v p) (hp : p ∈ V)
    (inside : v ∈ rim V (shadow V K)) (D : Pointed V) (t : ℝ) :
    ∃ z ∈ K, |SC.chartCoord D t p - dist (D.relative z) (direction t)| ≤
      3*localError tileConstant holder V := by
  obtain ⟨x,⟨hx,z,hz,hit⟩,e⟩ := tch.rim_neighbor inside
  have cmp := abs_dist_sub_le (D.relative (center x)) (D.relative z) (direction t)
  rw [D.relative_dist] at cmp
  have le : |SC.chartCoord D t x - dist (D.relative z) (direction t)| ≤
      localError tileConstant holder V :=
    cmp.trans (D.toDiskMap.power_mesh x hx _ (center_tile _) _ hit)
  refine ⟨z,hz,?_⟩
  rcases e with rfl|e
  · linarith only [le,abs_nonneg (SC.chartCoord D t x - dist (D.relative z) (direction t))]
  apply (abs_sub_le _ (SC.chartCoord D t x) _).trans
  exact (add_le_add (SC.chartCoord_mesh D t x hx p hp e) le).trans_eq (by ring)

def lens (D : Pointed V) (t h : ℝ) :=
  closedBall (0:ℂ) 1 ∩ closedBall (D.d * direction t) h

theorem lens_iff (D : Pointed V) (t h : ℝ) {z : ℂ} (cl : z ∈ closure (tileRegion V)) :
    z ∈ D.map '' lens D t h ↔ dist (D.relative z) (direction t) ≤ h := by
  rw [← D.relative_edge t,D.relative_dist,D.edge_project]
  constructor
  · rintro ⟨y,⟨hy,near⟩,rfl⟩
    rw [D.left hy]
    exact near
  exact fun le => ⟨_,⟨D.toDiskMap.project_closure cl,le⟩,D.right cl⟩

theorem chart_probe (hm : Active V m) (hn : Active V n)
    (D : Pointed V) (fine : localError tileConstant holder V ≤ h)
    (left : dist (D.relative (point m)) (direction t) ≤ h) (right : point n = D.edge t) :
    ∃ P : Probe (graph V) (middleVertex hm) (middleVertex hn),
      ∀ v ∈ P.sites, ∀ x ∈ V, Touches v x → SC.chartCoord D t x ≤ 4*h := by
  let K := D.map '' lens D t h
  have sub : K ⊆ closure (tileRegion V) := image_subset_iff.mpr
    (fun _ hz => D.toDiskMap.map_closure hz.1)
  have cont : ContinuousOn D.map (closedBall 0 1) := by
    rw [← closure_ball _ one_ne_zero];exact D.regular.2
  have conn : IsPreconnected K := ((convex_closedBall _ _).inter
    (convex_closedBall _ _)).isPreconnected.image D.map (cont.mono inter_subset_left)
  have start := (lens_iff D t h hm.point_closed).mpr left
  have stop := (lens_iff D t h hn.point_closed).mpr
    (by rw [right,D.relative_edge,dist_self];exact dist_nonneg.trans left)
  obtain ⟨P,pr⟩ := shadow_probe hm hn sub conn start stop
  refine ⟨P,?_⟩
  intro v hv x hx touch
  obtain ⟨z,hz,near⟩ := touch.projected hx (pr hv) D t
  have cmp := (lens_iff D t h (sub hz)).mp hz
  linarith only [cmp,(abs_le.mp near).2,fine]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
