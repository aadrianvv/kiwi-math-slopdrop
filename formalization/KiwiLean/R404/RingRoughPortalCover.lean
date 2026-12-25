import KiwiLean.R404.RingRoughPortalTest
import KiwiLean.R404.Dec25CorridorRegularPixels
import KiwiLean.R404.Dec25CorridorFixedShapeAnnulus

/-! Rasterize a round terminal strictly between two prescribed
radii. All axial walls avoid the rational grid, and no oppositely
rounded faces are on the same axial line. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Set Filter Metric
open scoped Classical Topology

def GenericRaster (F : Finset Pixel) : Prop :=
  (∀ p ∈ F, 0 < p.2) ∧ ∀ (a : Bool) (p : Pixel), p ∈ F → ∀ t ∈ F,
    let x := fun k : Pixel => if a then k.1.1 else k.1.2
    x p-p.2 ≠ x t+t.2 ∧ x p-p.2 ∉ range (fun q : ℚ => (q:ℝ)) ∧
      x p+p.2 ∉ range (fun q : ℚ => (q:ℝ))

theorem generic_cover {E : Type*} [MetricSpace E] (ax : E ≃ₜ (ℝ × ℝ))
    {K : Set E} (kc : IsCompact K) {r : ℝ} (rp : 0 < r) :
    ∃ F : Finset Pixel, GenericRaster F ∧ K ⊆ pixelUnion ax F ∧
      pixelUnion ax F ⊆ thickening r K := by
  obtain ⟨F,d,dp,pos,all⟩ := expandable_pixels ax kc rp
  obtain ⟨q,ok,good⟩ := common_regular_pixels (fun i : F => i.val) (fun i => pos _ i.property)
    (range (fun q : ℚ => (q:ℝ))) (countable_range _)
  obtain ⟨lo,hi⟩ := all q ok
  refine ⟨F.image (grow q),⟨?_,?_⟩,(self_subset_thickening dp K).trans lo,
    (self_subset_thickening dp _).trans hi⟩
  · intro j hj
    obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp hj
    exact mul_pos (zero_lt_one.trans ok.1) (pos i mem)
  intro a j hj k hk
  obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨t,mt,rfl⟩ := Finset.mem_image.mp hk
  exact good a ⟨i,mem⟩ ⟨t,mt⟩

end KiwiLean.R404.GPSRoom

namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Filter Metric Clock Corridor Seam.Arms KiwiLean.R404.GPSRoom
open scoped Classical Topology

theorem flat_disk {v u : ℝ} (vu : v < u) :
    ∃ F : Finset Pixel, GenericRaster F ∧ ∀ᶠ N : ℝ in atTop,
      inside (v*N) ⊆ pixelSites F N ∧ pixelSites F N ⊆ inside (u*N-1) := by
  let w := (v+u)/2
  obtain ⟨F,gen,lo,hi⟩ := generic_cover nativeAxes (isCompact_closedBall (0:Plane) v)
    (show 0 < w-v by unfold w; linarith)
  refine ⟨F,gen,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),
    ((tendsto_const_mul_atTop_of_pos (show 0 < u-w by unfold w;linarith)).mpr tendsto_id).eventually (eventually_gt_atTop (1:ℝ))] with N np gap
  constructor
  · exact fun z hz => lo (ball_subset_closedBall ((center_in_disk np z).mpr hz))
  intro z hz
  obtain ⟨x,hx,near⟩ := mem_thickening_iff.mp (hi hz)
  have ok : scaled N z ∈ physicalDisk w := by
    change dist (scaled N z) 0 < w
    linarith only [near,mem_closedBall.mp hx,dist_triangle (scaled N z) x 0]
  change euclideanRadius z < u*N-1
  change 1 < (u-w)*N at gap
  linarith only [(center_in_disk np z).mp ok,gap]

#print axioms flat_disk
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
