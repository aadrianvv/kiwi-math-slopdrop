import KiwiLean.R404.Dec23NineCartesianQuads

/-! A microscopic ordinary quad entirely inside an actual Voronoi hex,
with positive clearance from every competing site. The proof uses the
real Cartesian equilateral embedding and not an axial-square surrogate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set Metric MeasureTheory GPSQuad
open scoped ENNReal Topology

private theorem crossed_own_room (q : Quad Plane) {V : Set Plane}
    (inside : rectangle q ⊆ V) : crossed V q := by
  let f (t : ℝ) : Plane := q.chart.symm (t,0)
  have cf : Continuous f := q.chart.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have ct (t : ℝ) : q.chart (f t) = (t,0) := q.chart.apply_symm_apply _
  have rm {t : ℝ} (h : t ∈ Icc q.left q.right) : f t ∈ rectangle q := by
    change q.left ≤ (q.chart (f t)).1 ∧ _ ≤ q.right ∧ |(q.chart (f t)).2| ≤ q.halfWidth
    rw [ct]; exact ⟨h.1,h.2,by simpa only [abs_zero] using q.width_pos.le⟩
  refine ⟨f '' Icc q.left q.right,isCompact_Icc.image cf,isPreconnected_Icc.image _ cf.continuousOn,
    ?_,⟨f q.left,mem_image_of_mem _ ⟨le_rfl,q.left_lt_right.le⟩,?_⟩,
    f q.right,mem_image_of_mem _ ⟨q.left_lt_right.le,le_rfl⟩,?_⟩
  · rintro _ ⟨t,ht,rfl⟩; exact ⟨rm ht,inside (rm ht)⟩
  · change (q.chart (f q.left)).1 = q.left ∧ |(q.chart (f q.left)).2| ≤ q.halfWidth
    rw [ct]; exact ⟨rfl,by simpa only [abs_zero] using q.width_pos.le⟩
  · change (q.chart (f q.right)).1 = q.right ∧ |(q.chart (f q.right)).2| ≤ q.halfWidth
    rw [ct]; exact ⟨rfl,by simpa only [abs_zero] using q.width_pos.le⟩

def microscopicQuad {R : ℝ} (rp : 0 < R) (z : Site) : Quad Plane :=
  cartesianBox false ((scaled R z) 0) ((scaled R z) 1 - R⁻¹/5) (R⁻¹/5) (by positivity)

theorem microscopic_in_ball {R : ℝ} (rp : 0 < R) (z : Site) {x : Plane}
    (h : x ∈ rectangle (microscopicQuad rp z)) : dist x (scaled R z) < R⁻¹/2 := by
  let c := scaled R z
  let t := R⁻¹/5
  have tr : 0 < R⁻¹ := inv_pos.mpr rp
  have ht : 0 < t := by dsimp [t]; positivity
  change c 0 ≤ x 0 ∧ x 0 ≤ c 0 + t ∧ |x 1 - (c 1 - t + t)| ≤ t at h
  rw [sub_add_cancel] at h
  have d0 : |x 0-c 0| ≤ t := abs_le.mpr ⟨by linarith only [h.1,ht],by linarith only [h.2.1]⟩
  have d1 := h.2.2
  have s0 : (x 0-c 0)^2 ≤ t^2 := by simpa only [sq_abs] using sq_le_sq₀ (abs_nonneg _) ht.le |>.2 d0
  have s1 : (x 1-c 1)^2 ≤ t^2 := by simpa only [sq_abs] using sq_le_sq₀ (abs_nonneg _) ht.le |>.2 d1
  have eq : dist x c ^ 2 = (x 0-c 0)^2+(x 1-c 1)^2 := by
    rw [dist_eq_norm,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
    simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  apply (sq_lt_sq₀ dist_nonneg (by positivity : 0 ≤ R⁻¹/2)).mp
  change dist x c ^ 2 < (R⁻¹/2)^2
  dsimp only [t] at s0 s1
  nlinarith only [eq,s0,s1,sq_pos_of_pos tr]

theorem microscopic_iff {R : ℝ} (rp : 0 < R) (w : Config) (z : Site) :
    microscopicQuad rp z ∈ (encode R rp w).crossed ↔ w z = true := by
  rw [encode_exact]
  constructor
  · rintro ⟨K,_,_,sub,⟨x,hx,_⟩,_⟩
    obtain ⟨hq,hw⟩ := sub hx
    obtain ⟨y,hy,inTile⟩ := mem_iUnion₂.mp hw
    have same : z = y := by
      by_contra no
      have near := microscopic_in_ball rp z hq
      have other := inTile z
      have tri := dist_triangle (scaled R z) x (scaled R y)
      rw [dist_comm (scaled R z) x] at tri
      have sep := equilateral_centers_separated rp no
      change dist x (scaled R y) ≤ dist x (scaled R z) at other
      linarith
    exact same ▸ hy
  · intro wz
    apply crossed_own_room
    intro x hx
    apply mem_iUnion₂.mpr
    exact ⟨z,wz,half_mesh_closedBall_subset_tile rp z (show dist x (scaled R z) ≤ R⁻¹/2 from (microscopic_in_ball rp z hx).le)⟩

#print axioms microscopic_in_ball
#print axioms microscopic_iff
end KiwiLean.R404.Triangular.GPSPlane
end

