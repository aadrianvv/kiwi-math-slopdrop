import KiwiLean.R398.PeelRingPower

/-!
# Chart coordinates on tiles and exposed boundary edges

We use the image of the center for the layer coordinate. Adjacent
sites are close in this coordinate because the shared edge midpoint
belongs to both closed Voronoi tiles. Only a tile-diameter bound,
not a Lipschitz bound on the conformal map, is required.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

theorem unit_distance {x y : Site} (e : adjacent x y) : dist (center x) (center y) = 1 := by
  obtain ⟨d,h|h⟩ := adjacent_has_unit_orientation e
  · rw [dist_comm,center_diff,h,add_sub_cancel_left,euclideanRadius_unit]
  · rw [center_diff,h,add_sub_cancel_left,euclideanRadius_unit]

theorem separated {x y : Site} (ne : x ≠ y) : 1 ≤ dist (center x) (center y) := by
  by_contra! h
  have cmp : euclideanRadius (y-x) ≤ 4/3 := by
    rw [← center_diff,dist_comm];linarith
  obtain ⟨a,b,c⟩ := close_site cmp
  simp only [Prod.fst_sub,Prod.snd_sub] at a b c
  rw [abs_lt] at a b c
  have either : x = y ∨ adjacent x y := by
    rw [Prod.ext_iff,adjacent]
    simp only [abs_eq (by norm_num : (0:ℤ) ≤ 1)]
    omega
  exact h.ne (unit_distance (either.resolve_left ne))

def middle (x y : Site) := (center x + center y)/2

theorem middle_tile {x y : Site} (e : adjacent x y) : middle x y ∈ tile x := by
  have eq : dist (middle x y) (center x) = 1/2 := by
    rw [dist_eq_norm,show middle x y - center x = (center y - center x)/2 by unfold middle;ring,
      norm_div,Complex.norm_ofNat,← dist_eq_norm,unit_distance (adjacent_symm e)]
  intro t
  rcases eq_or_ne x t with rfl|ne
  · exact le_rfl
  · have tr := dist_triangle (center x) (middle x y) (center t)
    rw [dist_comm (center x) (middle x y)] at tr
    linarith only [tr,eq,separated ne]

theorem center_tile (x : Site) : center x ∈ tile x := by
  intro t
  rw [dist_self]
  exact dist_nonneg

structure Gauge (V W : Set Site) (ε : ℝ) where
  finite : V.Finite
  chart : Chart V
  project : ℂ → ℂ
  tip : ℂ
  unit : ‖tip‖ = 1
  inverse : ∀ z ∈ ball (0:ℂ) 1, project (chart.map z) = z
  diameter : ∀ x ∈ V, ∀ z ∈ tile x, ∀ w ∈ tile x, dist (project z) (project w) ≤ ε
  edge : ∀ x ∈ V, ∀ y ∈ W, adjacent x y → dist (project (middle x y)) tip ≤ ε

namespace Gauge

variable {V W : Set Site} {ε : ℝ} (g : Gauge V W ε)

def coord (x : Site) := dist (g.project (center x)) g.tip

theorem mesh : MeshBound V g.coord (2*ε) := by
  intro x hx y hy e
  apply (abs_dist_sub_le _ _ _).trans
  have left := g.diameter x hx (middle x y) (middle_tile e) (center x) (center_tile _)
  have right := g.diameter y hy (center y) (center_tile _) (middle x y)
    (by rw [middle,add_comm];exact middle_tile (adjacent_symm e))
  exact (dist_triangle _ (g.project (middle x y)) _).trans (by linarith only [left,right])

theorem near {x : Site} (a : available V W x) : g.coord x ≤ 2*ε := by
  obtain ⟨hx,y,hy,e⟩ := a
  have left := g.diameter x hx (center x) (center_tile _) (middle x y) (middle_tile (adjacent_symm e))
  have right := g.edge x hx y hy (adjacent_symm e)
  exact (dist_triangle _ (g.project (middle x y)) _).trans (by linarith only [left,right])

end Gauge
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
