import KiwiLean.R404.Dec24DiskBoundaryCoasts

/-! No boundary-geometry premise is needed for the canonical digital disk.
Both versions of the alternating four-arm sharp law use the same constant. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Clock
open Set Filter MeasureTheory KiwiLean.R398.Arm
open scoped Topology
theorem canonical_boundary_circle {R:ℝ} (rp:0≤R) :
    BoundaryCircle (disk R) R 1 := by
  refine ⟨disk_finite R,disk_zero rp,?_⟩
  intro x hx y hy edge
  have hx' : euclideanRadius x ≤ R := hx
  have hy' : R < euclideanRadius y := lt_of_not_ge hy
  refine ⟨center x,?_,?_⟩
  · intro t
    rw [dist_self]
    exact dist_nonneg
  · rw [center_norm,abs_of_nonpos (sub_nonpos.mpr hx')]
    linarith only [hy',adjacent_euclideanRadius_le edge]

theorem canonical_boundary_circles :
    ∀ᶠ R:ℝ in atTop, BoundaryCircle (disk R) R 1 :=
  (eventually_ge_atTop (0:ℝ)).mono fun _ h => canonical_boundary_circle h

theorem annular_sharp_from_center {D:ℝ→Set Site}{C d:ℝ}
    (h:DiskDomains D C)(sharp:Sharp (fun R=>weight (diskExit R)) d) :
    Sharp (fun R=>annularWeight (D R)) d := by
  have lo := sharp.shift (C+1)
  have hi := sharp.shift (-(C+1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [h.sandwich,h.neighbors,eventually_ge_atTop (0:ℝ)] with R hs hn rp
    change weight (diskExit (R+(C+1)))*R^(5/4:ℝ) ≤ annularWeight (D R)*R^(5/4:ℝ)
    rw [annularWeight, annularArms_eq (D R) hn, ← weight]
    exact mul_le_mul_of_nonneg_right (weight_mono hs.1) (Real.rpow_nonneg rp _)
  · filter_upwards [h.sandwich,h.neighbors,eventually_ge_atTop (0:ℝ)] with R hs hn rp
    change annularWeight (D R)*R^(5/4:ℝ) ≤ weight (diskExit (R+(-(C+1))))*R^(5/4:ℝ)
    rw [annularWeight,annularArms_eq (D R) hn,←weight,←sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_right (weight_mono hs.2) (Real.rpow_nonneg rp _)

theorem canonical_annular_sharp {d:ℝ}(sharp:Sharp (fun R=>weight (diskExit R)) d) :
    Sharp (fun R=>annularWeight (disk R)) d :=
  annular_sharp_from_center (disk_domains_of_boundary_circles canonical_boundary_circles) sharp

#print axioms canonical_boundary_circles
#print axioms canonical_annular_sharp
end KiwiLean.R404.Triangular.Clock
end
