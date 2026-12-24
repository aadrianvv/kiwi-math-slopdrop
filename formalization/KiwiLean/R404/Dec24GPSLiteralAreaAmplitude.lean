import KiwiLean.R404.Dec24GPSCommonTwoPointAmplitude
import KiwiLean.R404.Dec23ClockSquareCore

/-! The two published one-arm normalizations, in their literal geometries.
GPS §2.1 convention at the inner lattice scale is a single site, with an
outer *square*. Camia uses its open cluster of closed hexagons hitting a
Euclidean *circle*. Neither is assumed equal to a last-centre radius. -/
noncomputable section
namespace KiwiLean.R404.Triangular.AreaAmplitude
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open scoped ENNReal Topology

/-- The union of the actual closed hexagons in the open origin cluster is
preconnected, including the empty (closed-origin) case. -/
theorem cluster_tiles_preconnected (ω : Config) :
    IsPreconnected (⋃ z ∈ originCluster ω, tile z) := by
  apply IsPreconnected.biUnion_of_reflTransGen (fun i _ => (tile_convex i).isPreconnected)
  intro x hx y hy
  have wx := mem_originCluster_iff_walk.mp hx
  obtain ⟨ox,path⟩ := wx.symm.trans (mem_originCluster_iff_walk.mp hy)
  induction path with
  | refl => exact .refl
  | @tail a b prev edge ih =>
    have ina := mem_originCluster_iff_walk.mpr (wx.trans ⟨ox,prev⟩)
    refine (ih ina).tail ⟨⟨middle a b,middle_tile edge.1,?_⟩,ina⟩
    rw [show middle a b = middle b a by unfold middle;rw [add_comm]]
    exact middle_tile (adjacent_symm edge.1)

/-- The single layer of lattice discretization error in the original
Camia event, not an asymptotic equality built into a definition. -/
theorem camia_circle_between_centres {r : ℝ} (pos : 0 ≤ r) :
    diskProb r ≤ camiaCircle r ∧ camiaCircle r ≤ diskProb (r-1) := by
  constructor
  · apply measureReal_mono ?_ (measure_ne_top _ _)
    rintro ω ⟨y,hy,far⟩
    have org : (0:Site) ∈ originCluster ω :=
      mem_originCluster_iff_walk.mpr (Walk.refl (mem_originCluster_iff_walk.mp hy).1)
    have h₀ : ‖center 0‖ ≤ r := by simpa only [center_norm,euclideanRadius_zero] using pos
    have h₁ : r ≤ ‖center y‖ := by rwa [center_norm]
    have iv := (cluster_tiles_preconnected ω).intermediate_value
      (mem_iUnion₂.mpr ⟨0,org,center_tile _⟩) (mem_iUnion₂.mpr ⟨y,hy,center_tile _⟩)
      continuous_norm.continuousOn ⟨h₀,h₁⟩
    obtain ⟨w,hw,eq⟩ := iv
    obtain ⟨s,hs,sw⟩ := mem_iUnion₂.mp hw
    exact ⟨s,hs,w,sw,eq⟩
  · apply measureReal_mono ?_ (measure_ne_top _ _)
    rintro ω ⟨z,hz,w,hw,eq⟩
    refine ⟨z,hz,?_⟩
    have tr := dist_triangle w (center z) 0
    rw [dist_zero_right,dist_zero_right,center_norm] at tr
    linarith only [tr,tile_bound hw,eq]

theorem camia_from_centre_amplitude {p c : ℝ}
    (h : Tendsto (fun r : ℝ => r^p*diskProb r) atTop (𝓝 c)) :
    Tendsto (fun r : ℝ => r^p*camiaCircle r) atTop (𝓝 c) := by
  have shift : Tendsto (fun r : ℝ => r-1) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id
  have ratio : Tendsto (fun r : ℝ => (r-1)/r) atTop (𝓝 1) := by
    have hd := (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_inv_atTop_zero
    rw [sub_zero] at hd
    apply hd.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    field_simp [rp.ne']
  have pow : Tendsto (fun r : ℝ => ((r-1)/r)^p) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using ratio.rpow_const (p:=p) (Or.inl one_ne_zero)
  have shifted : Tendsto (fun r : ℝ => r^p*diskProb (r-1)) atTop (𝓝 c) := by
    have q := (h.comp shift).div pow one_ne_zero
    rw [div_one] at q
    apply q.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r big
    have rp : 0 < r := zero_lt_one.trans big
    have sp : 0 < r-1 := sub_pos.mpr big
    change (r-1)^p*diskProb (r-1) / (((r-1)/r)^p) = r^p*diskProb (r-1)
    rw [Real.div_rpow sp.le rp.le]
    field_simp [(Real.rpow_pos_of_pos sp p).ne',(Real.rpow_pos_of_pos rp p).ne']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h shifted
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r rp
    exact mul_le_mul_of_nonneg_left (camia_circle_between_centres rp).1 (Real.rpow_nonneg rp p)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r rp
    exact mul_le_mul_of_nonneg_left (camia_circle_between_centres rp).2 (Real.rpow_nonneg rp p)

/-- The single origin hexagon's open cluster meets the boundary of the
fixed physical unit square, in the mesh 1/r representation. -/
def gpsAreaBox (r : ℝ) : ℝ := (siteLaw critical).real
  {ω | ∃ z ∈ originCluster ω, z ∈ Clock.unitRim r⁻¹}
private def gpsExterior (r : ℝ) : ℝ := (siteLaw critical).real
  {ω | ∃ z ∈ originCluster ω, z ∈ Clock.exterior r}

private theorem gpsExterior_antitone : Antitone gpsExterior := by
  intro r s rs
  apply measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨z,hz,w,wt,far⟩
  exact ⟨z,hz,w,wt,rs.trans far⟩

theorem gpsAreaBox_eq_exterior {r : ℝ} (rp : 0 < r) : gpsAreaBox r = gpsExterior r := by
  unfold gpsAreaBox gpsExterior
  rw [Clock.unitRim_eq rp]
  apply congrArg (siteLaw critical).real
  ext ω
  constructor
  · rintro ⟨z,hz,w,wt,hit⟩
    exact ⟨z,hz,w,wt,hit.ge⟩
  · rintro ⟨z,hz,out⟩
    have near : Clock.square (center 0) ≤ r :=
      (Clock.square_le_norm _).trans ((center_norm 0).trans_le (euclideanRadius_zero.trans_le rp.le))
    obtain ⟨y,hy,path⟩ := Clock.hit_rim near (mem_originCluster_iff_walk.mp hz) out
    exact ⟨y,mem_originCluster_iff_walk.mpr path,hy⟩

/-- Original one-arm *area* clock: one positive GPS two-point asymptotic,
one positive Camia two-point asymptotic, and the ranked R398 centre-disk
amplitude determine the answer at EVERY real mesh. The two-point
numerator is literally the same, and the square/disk factor need not
equal one. No absolute box amplitude, annular-area law or marked limit
is an input. -/
theorem published_area_amplitude {A B c p : ℝ} (goodA : 0 < A) (goodB : 0 < B) (goodc : 0 < c)
    (gps : Tendsto (fun n : ℕ => twoPoint n / gpsAreaBox n ^ 2) atTop (𝓝 A))
    (camia : Tendsto (fun n : ℕ => twoPoint n / camiaCircle n ^ 2) atTop (𝓝 B))
    (disk : Tendsto (fun r : ℝ => r^p*diskProb r) atTop (𝓝 c)) :
    0 < c*Real.sqrt (B/A) ∧ Tendsto (fun r : ℝ => r^p*gpsAreaBox r) atTop (𝓝 (c*Real.sqrt (B/A))) := by
  have g : Tendsto (fun n : ℕ => twoPoint n / gpsExterior n ^ 2) atTop (𝓝 A) := by
    apply gps.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [gpsAreaBox_eq_exterior (by exact_mod_cast hn : 0 < (n:ℝ))]
  obtain ⟨pos,lim⟩ := gps_amplitude_from_two_point_laws gpsExterior
    (by intro r; unfold gpsExterior; positivity) gpsExterior_antitone
    goodA goodB goodc g camia (camia_from_centre_amplitude disk)
  refine ⟨pos,lim.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [gpsAreaBox_eq_exterior hr]

#print axioms cluster_tiles_preconnected
#print axioms camia_circle_between_centres
#print axioms published_area_amplitude
end KiwiLean.R404.Triangular.AreaAmplitude
end
