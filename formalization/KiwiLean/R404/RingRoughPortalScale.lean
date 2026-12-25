import KiwiLean.R404.RingRoughPortalSignals

/-! Buffered rational parameters for the two square rows. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Filter MeasureTheory Clock Corridor Seam.Arms
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

theorem portal_scales {i j v : ℝ} (ip : 0 < i) (ij : i < j) (wide : 4*j < v) :
    ∃ a : ℚ, 0 < (a:ℝ) ∧ 4*(a:ℝ) < v ∧ ∃ C : ℕ, 4 ≤ C ∧
      ∀ m : ℕ, 4 ≤ m → ∀ᶠ N : ℝ in atTop,
        let r := roadWidth a C m N
        RoadScale (C*m) r (m*r) ⌊i*N⌋₊ (v*N) ∧ (C*m)*r ≤ ⌊j*N⌋₊ := by
  obtain ⟨p,low,pj⟩ := exists_rat_btwn ij
  obtain ⟨q,pq,high⟩ := exists_rat_btwn pj
  obtain ⟨C,cp,all⟩ := road_scales (ip.trans low) pq (show 4*(q:ℝ) < v by linarith)
  refine ⟨(p+q)/2,by push_cast; linarith,by push_cast; linarith,C,cp,?_⟩
  intro m big
  push_cast
  filter_upwards [all m big,eventually_gt_atTop (0:ℝ)] with N ready np
  obtain ⟨scale,small⟩ := ready
  refine ⟨{ scale with low := ?_ },small.trans (Nat.floor_mono
    (mul_le_mul_of_nonneg_right high.le np.le))⟩
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.floor_mono (mul_le_mul_of_nonneg_right low.le np.le)) _) _) scale.low

theorem RoadScale.raise {l r h s : ℕ} {u v : ℝ} (scale : RoadScale l r h s v) (vu : v ≤ u) :
    RoadScale l r h s u :=
  {scale with high := scale.high.trans_le (sub_le_sub vu le_rfl)}

#print axioms portal_scales
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
