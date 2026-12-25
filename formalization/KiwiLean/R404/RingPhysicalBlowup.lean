import KiwiLean.R404.RingRimRoomRuns
import KiwiLean.R398.ArmDisk
import KiwiLean.R398.ArmRadius
/-! # Literal remote lattice replicas of bounded connected physical sets
Blow up the same physical set, take its full Voronoi shadow and fill precisely
the finite complementary lattice components. This gives a true finite domain,
not a new kernel law or a substitute disk. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Metric Complex KiwiLean.R404.Triangular
def physicalBlowup (c:ℝ) (E:Set ℂ) : Set Site := roomHull (wholeShadow (dilate c E))
theorem dilate_norm (c:ℝ) (non:0≤c) (z:ℂ) : ‖(c:ℂ)*z‖=c*‖z‖:=by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg non]
theorem blowup_shadow_bounded {c B:ℝ} (cp:0<c) {E:Set ℂ} (bound:∀z∈E,‖z‖≤B) :
    wholeShadow (dilate c E)⊆disk (c*B+1) := by
  rintro x ⟨z,⟨w,ew,rfl⟩,hit⟩
  have d:=dist_triangle (center x) ((c:ℂ)*w) 0
  rw [dist_zero_right,dist_zero_right,center_norm,dilate_norm c cp.le,dist_comm (center x)] at d
  change euclideanRadius x≤c*B+1
  linarith only [d,tile_bound hit,mul_le_mul_of_nonneg_left (bound w ew) cp.le]

theorem physical_blowup_domain {E:Set ℂ} (conn:IsPreconnected E) (zero:(0:ℂ)∈E)
    {B c:ℝ} (bound:∀z∈E,‖z‖≤B) (cp:0<c):
    Domain (physicalBlowup c E) ∧ dilate c E⊆unionTiles (physicalBlowup c E) ∧
      physicalBlowup c E⊆disk (c*B+1) := by
  let S:=wholeShadow (dilate c E)
  have joined:IsPreconnected (dilate c E):=conn.image _ (continuous_const.mul continuous_id).continuousOn
  have bp:0≤B:=by simpa only [norm_zero] using bound 0 zero
  have dom:=disk_domain (show 0≤c*B+1 by positivity)
  have inside:=roomHull_inside dom (blowup_shadow_bounded cp bound)
  have cent:center 0=0:=by apply norm_eq_zero.mp;rw [center_norm];simp [euclideanRadius,equilateral]
  have zero':(0:Site)∈S:=
    ⟨0,⟨0,zero,mul_zero _⟩,by rw [←cent];exact center_tile _⟩
  refine ⟨⟨dom.1.subset inside,source_subset_roomHull _ zero',?_,fun _ h=>hull_no_holes S h⟩,?_,inside⟩
  · intro x hx
    exact (roomHull_walk (fun _ a _ b=>whole_shadow_walk joined a b) zero' hx).symm
  intro z hz
  obtain ⟨s,t⟩:=tile_near z
  exact mem_union.mpr ⟨_,source_subset_roomHull _ ⟨z,hz,t⟩,t⟩
#print axioms physical_blowup_domain
end KiwiLean.R398.Arm.Transform.Stop.Peel
