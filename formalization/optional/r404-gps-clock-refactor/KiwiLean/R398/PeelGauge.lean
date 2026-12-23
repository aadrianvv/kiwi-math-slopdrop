import KiwiLean.R398.PeelRingPower
import KiwiLean.R398.Dec23ElementaryTiles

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
