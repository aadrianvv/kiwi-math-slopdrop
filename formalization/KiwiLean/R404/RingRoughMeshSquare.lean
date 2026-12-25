import KiwiLean.R404.RingRoughMeshGeometry

/-! The integer square width lies between the half and full real
widths. This gives opposite orders for the two deterministic colours. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter Metric RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam.Arms PivotalAngle.Amplitude
open scoped Topology Classical

theorem ordered_widths (ρ η : ℝ) {a b N : ℝ} (ab : a*N ≤ b*N) (S : PathPanel) :
    panelPrice ρ a η N true S ≤ panelPrice ρ b η N true S ∧
    panelPrice ρ b η N false S ≤ panelPrice ρ a η N false S := by
  have sub : boxAround 0 ⌊a*N⌋₊ ⊆ boxAround 0 ⌊b*N⌋₊ := by
    intro x hx
    exact (show latticeDist 0 x ≤ ⌊a*N⌋₊ from hx).trans (Nat.floor_mono ab)
  constructor
  · refine div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter Subset.rfl ?_))
      (Bridge.mass_nn _)
    rintro ω ⟨x,hx,y,hy,path⟩
    refine ⟨x,hx,y,hy,path.mono (inter_subset_inter ?_ Subset.rfl)⟩
    intro v hv
    by_cases inV : v ∈ boxAround 0 ⌊b*N⌋₊
    · simp [openSites,square,inV]
    simpa [openSites,square,inV,mt (@sub v) inV] using hv
  refine div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter Subset.rfl ?_))
    (Bridge.mass_nn _)
  rintro ω ⟨x,hx,y,hy,path⟩
  refine ⟨x,hx,y,hy,path.mono (inter_subset_inter ?_ Subset.rfl)⟩
  intro v hv
  by_cases inV : v ∈ boxAround 0 ⌊b*N⌋₊
  · simp [openSites,square,inV] at hv
  simpa [openSites,square,inV,mt (@sub v) inV] using hv

def anchorWidth (δ N : ℝ) := δ*anchor N/N

theorem anchor_widths {δ N : ℝ} (dp : 0 < δ) (np : 2 ≤ N) :
    δ/2*N ≤ anchorWidth δ N*N ∧ anchorWidth δ N*N ≤ δ*N := by
  obtain ⟨le,small⟩ := anchor_bounds (show 1 ≤ N by linarith)
  rw [anchorWidth,div_mul_cancel₀ _ (show N ≠ 0 by linarith)]
  constructor
  · rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) dp.le
  exact mul_le_mul_of_nonneg_left le dp.le

#print axioms ordered_widths
#print axioms anchor_widths
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
