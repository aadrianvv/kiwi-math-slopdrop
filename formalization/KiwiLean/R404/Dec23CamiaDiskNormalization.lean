import KiwiLean.R404.Dec23CCKCalibration
import KiwiLean.R398.Dec23ElementaryTileGeometry
import KiwiLean.R398.TileBounds

/-! Camia, *Conformal covariance of connection probabilities and fields in 2D
critical percolation* (arXiv:2203.08167), (1.15), §§2–3, formulates convergence
of unlabelled cluster-area measures in units η²/π_η with π_η the probability
that the origin's open **hexagon cluster** meets the Euclidean unit circle.
We check the actual closed-tile convention, not the event that the center of
a hexagon lies on a circle. The sharp one-arm prefactor has the same limit
under the two definitions. Nothing here asserts the area-ensemble theorem. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open scoped ENNReal Topology

def camiaCircleArm (R:ℝ):Set Config:=
  {ω|∃x∈originCluster ω,∃z∈tile x,‖z‖=R}

theorem measurable_camiaCircleArm (R:ℝ):MeasurableSet (camiaCircleArm R):=by
  have eq:camiaCircleArm R=⋃ x:{x:Site // ∃z∈tile x,‖z‖=R},{ω:Config|x.val∈originCluster ω}:=by
    ext ω
    simp [camiaCircleArm,and_comm]
  rw [eq]
  exact MeasurableSet.iUnion (fun x=>measurableSet_mem_originCluster x)

theorem camia_circle_sandwich {R:ℝ} (rp:0<R):
    {ω|EuclideanArm R ω}⊆camiaCircleArm R ∧
     camiaCircleArm R⊆{ω|EuclideanArm (R-1) ω}:=by
  constructor
  · rintro ω ⟨x,hx,far⟩
    by_contra miss
    have inside {i:Site} (w:Walk (openSites ω) 0 i) {z:ℂ} (zi:z∈tile i) (near:‖z‖≤R):
        ∀u∈tile i,‖u‖<R:=by
      intro u ui
      by_contra! edge
      have iv:Icc ‖z‖ ‖u‖⊆(fun v:ℂ=>‖v‖) '' tile i:=
        (tile_convex i).isPreconnected.intermediate_value zi ui continuous_norm.continuousOn
      exact miss ⟨i,mem_originCluster_iff_walk.mpr w,iv ⟨near,edge⟩⟩
    have aux {i:Site} (w:Walk (openSites ω) 0 i):∀u∈tile i,‖u‖<R:=by
      obtain ⟨h0,w0⟩:=w
      induction w0 with
      | refl =>
        exact inside (Walk.refl h0) (center_tile _) (by rw [center_norm,euclideanRadius_zero];exact rp.le)
      | @tail a b prev he ih =>
        have left:=middle_tile he.1
        have right:middle a b∈tile b:=by
          rw [show middle a b=middle b a by unfold middle;rw [add_comm]]
          exact middle_tile (adjacent_symm he.1)
        exact inside ⟨h0,prev.tail he⟩ right (ih _ left).le
    exact far.not_gt (by simpa only [center_norm] using aux (mem_originCluster_iff_walk.mp hx) (center x) (center_tile _))
  · rintro ω ⟨x,hx,z,hz,E⟩
    refine ⟨x,hx,?_⟩
    have B:=tile_bound hz
    rw [dist_eq_norm] at B
    have H:=norm_le_insert' z (center x)
    rw [center_norm,E] at H
    linarith

theorem camia_hex_disk_prefactor {c:ℝ}
    (disk:Tendsto (fun R:ℝ=>R^armExponent*diskProb R) atTop (𝓝 c)):
    Tendsto (fun R:ℝ=>R^armExponent*(siteLaw critical).real (camiaCircleArm R)) atTop (𝓝 c):=by
  have inf:Tendsto (fun R:ℝ=>R-1) atTop atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with R hR
    linarith
  have ratio:Tendsto (fun R:ℝ=>R/(R-1)) atTop (𝓝 1):=by
    have H:=(tendsto_inv_atTop_zero.comp inf).const_add 1
    rw [add_zero] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
    change 1+(R-1)⁻¹=R/(R-1)
    field_simp [(sub_pos.mpr hR).ne']; ring
  have hi:Tendsto (fun R:ℝ=>R^armExponent*diskProb (R-1)) atTop (𝓝 c):=by
    have H:=(ratio.rpow_const (p:=armExponent) (Or.inl one_ne_zero)).mul (disk.comp inf)
    rw [Real.one_rpow,one_mul] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
    have p:=sub_pos.mpr hR
    change (R/(R-1))^armExponent*((R-1)^armExponent*diskProb (R-1))=_
    rw [Real.div_rpow ((zero_lt_one.trans hR).le) p.le]
    field_simp [(Real.rpow_pos_of_pos p armExponent).ne']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' disk hi
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
    exact mul_le_mul_of_nonneg_left (measureReal_mono (camia_circle_sandwich rp).1 (measure_ne_top _ _)) (Real.rpow_nonneg rp.le _)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
    exact mul_le_mul_of_nonneg_left (measureReal_mono (camia_circle_sandwich rp).2 (measure_ne_top _ _)) (Real.rpow_nonneg rp.le _)

/-- Conversion of Camia's literal counting unit to the R404 bare unit
R^(-91/48); their quotient tends to the reciprocal disk prefactor. -/
theorem camia_area_weight_ratio {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun R:ℝ=>R^armExponent*diskProb R) atTop (𝓝 c)):
    Tendsto (fun R:ℝ=>R^volumeExponent*(R⁻¹^2/(siteLaw critical).real (camiaCircleArm R))) atTop (𝓝 c⁻¹):=by
  apply ((camia_hex_disk_prefactor disk).inv₀ hc.ne').congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  have ex:R^volumeExponent*R^armExponent=R^2:=by
    rw [←Real.rpow_add rp,show volumeExponent+armExponent=(2:ℝ) by norm_num [volumeExponent,armExponent],Real.rpow_two]
  change (R^armExponent*(siteLaw critical).real (camiaCircleArm R))⁻¹=_
  rw [mul_inv_rev,inv_pow,div_eq_mul_inv]
  have e:(R^armExponent)⁻¹=R^volumeExponent*(R^2)⁻¹:=by
    field_simp [(Real.rpow_pos_of_pos rp armExponent).ne',rp.ne']
    linarith only [ex]
  rw [e]
  ring

#print axioms measurable_camiaCircleArm
#print axioms camia_circle_sandwich
#print axioms camia_hex_disk_prefactor
#print axioms camia_area_weight_ratio
end KiwiLean.R404.Triangular.RecordCross
end
