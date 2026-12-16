import KiwiLean.R398.PeelCoordinate
import KiwiLean.R398.PeelChart

/-!
# One tile controls both radial loss and the new boundary

Every point of the new boundary lying strictly inside the old region
belongs to the removed tile, even when other components are discarded.
If the removed tile has small disk diameter and touches the tip, the
old chart disk of radius one minus that diameter is retained.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

theorem replacement_tile {V : Set Site} {p : Site} (fin : V.Finite)
    {z : ℂ} (old : z ∈ tileRegion V) (new : z ∈ closure (tileRegion (keep V p)))
    (border : z ∉ tileRegion (keep V p)) : z ∈ tile p := by
  by_contra outside
  have kept : z ∈ unionTiles (keep V p) :=
    closure_minimal interior_subset
      (closed_union (fin.subset (fun _ h => (keep_mem h).1))) new
  have gone : IsClosed (unionTiles (discard V p)) :=
    closed_union (fin.subset (fun _ h => h.1.1))
  let G := tileRegion V \ (tile p ∪ unionTiles (discard V p))
  have op : IsOpen G := isOpen_interior.sdiff ((tile_closed p).union gone)
  have incl : G ⊆ unionTiles (keep V p) := fun _ h =>
    (cover_delete h.1 (fun t => h.2 (Or.inl t))).resolve_right (fun k => h.2 (Or.inr k))
  exact border (interior_maximal incl op ⟨old,fun e => e.elim outside
    (Set.disjoint_left.mp (disjoint_delete V p) kept)⟩)

namespace DiskMap

variable {V : Set Site} (D : DiskMap V)

def chart : Chart V where
  map := D.map
  zero := D.zero
  diff := D.regular.1
  into := D.into
  extremal := D.extremal

theorem boundary {z : ℂ} (hz : ‖z‖ = 1) : D.map z ∉ tileRegion V := by
  intro inside
  have le : z ∈ closedBall (0:ℂ) 1 := by rw [mem_closedBall,dist_zero_right,hz]
  have lt := D.onto inside
  rw [D.left le,mem_ball,dist_zero_right,hz] at lt
  exact lt.false

theorem inside {z : ℂ} (hz : z ∈ closure (tileRegion V)) (lt : ‖D.project z‖ < 1) :
    z ∈ tileRegion V := by
  rw [← D.right hz]
  exact D.into (by rwa [mem_ball,dist_zero_right])

def Mesh (r : ℝ) : Prop :=
  ∀ x ∈ V, ∀ z ∈ tile x, ∀ w ∈ tile x, dist (D.project z) (D.project w) ≤ r

theorem retain {p : Site} {r : ℝ} {d : ℂ}
    (fin : V.Finite) (zero : (0:Site) ∈ V) (hp : p ∈ V)
    (mesh : D.Mesh r) (rp : 0 ≤ r) (rs : r < 1)
    (unit : ‖d‖ = 1) (tip : D.map d ∈ tile p) :
    (1-r)*radius V ≤ radius (keep V p) := by
  have small : 0 < 1-r := sub_pos.mpr rs
  have le : 1-r ≤ 1 := sub_le_self _ rp
  apply D.chart.radius_lower (fin.subset (fun _ h => (keep_mem h).1)) small le
  apply protected_delete fin zero (D.chart.connected le) (D.chart.origin small) (D.chart.inside le)
  apply Set.disjoint_left.mpr
  rintro z ⟨w,hw,rfl⟩ hit
  have near := mesh p hp (D.map d) tip (D.map w) hit
  have cl : d ∈ closedBall (0:ℂ) 1 := by rw [mem_closedBall,dist_zero_right,unit]
  rw [D.left cl,D.left (ball_subset_closedBall (ball_subset_ball le hw))] at near
  rw [mem_ball,dist_zero_right] at hw
  have tr := dist_triangle d w 0
  rw [dist_zero_right,dist_zero_right,unit] at tr
  linarith only [tr,near,hw]

end DiskMap
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
