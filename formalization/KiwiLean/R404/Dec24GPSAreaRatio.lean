import KiwiLean.R404.Dec24GPSFromRank16Square

/-! The microscopic first moment uses only the box amplitude, which is
already supplied by (the square specialization of) R398. No extra disk
prefactor comparison or assumed continuum covariance is needed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.AreaAmplitude
open Set Filter Real Metric MeasureTheory KiwiLean.R398 KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open scoped ENNReal Topology

theorem disk_le_half_square {r : ℝ} (rp : 0 < r) : diskProb r ≤ gpsAreaBox (r/2) := by
  rw [gpsAreaBox_eq_exterior (half_pos rp)]
  apply measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨z,hz,far⟩
  refine ⟨z,hz,center z,center_tile z,?_⟩
  have nrm := Complex.norm_le_abs_re_add_abs_im (center z)
  rw [center_norm] at nrm
  change r / 2 ≤ max |(center z).re| |(center z).im|
  linarith only [far,nrm,le_max_left |(center z).re| |(center z).im|,le_max_right |(center z).re| |(center z).im|]

theorem square_ratio {c p d : ℝ} (cp : 0 < c) (dp : 0 < d)
    (box : Tendsto (fun r : ℝ => r^p*gpsAreaBox r) atTop (𝓝 c)) :
    Tendsto (fun r : ℝ => gpsAreaBox (d*r)/gpsAreaBox r) atTop (𝓝 (1/d^p)) := by
  have grow := tendsto_id.const_mul_atTop dp
  have h := ((box.comp grow).div box cp.ne').div_const (d^p)
  rw [div_self cp.ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  change ((d*r)^p*gpsAreaBox (d*r)/(r^p*gpsAreaBox r))/(d^p) = _
  rw [Real.mul_rpow dp.le rp.le]
  field_simp [(Real.rpow_pos_of_pos dp p).ne',(Real.rpow_pos_of_pos rp p).ne']

theorem disk_to_original_area_eventually_bounded {c p : ℝ} (cp : 0 < c)
    (box : Tendsto (fun r : ℝ => r^p*gpsAreaBox r) atTop (𝓝 c))
    (positive : ∀ r : ℝ, 0 < r → 0 < gpsAreaBox r) {b : ℝ} (bp : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, diskProb (r*b/2) ≤ C*gpsAreaBox r := by
  let d := b/4
  have dp : 0 < d := by dsimp [d]; positivity
  let K := 1 / d^p
  have kp : 0 < K := by dsimp [K]; positivity
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),(square_ratio cp dp box).eventually_lt_const
    (show 1/d^p < K+1 by dsimp [K]; linarith)] with r rp ratio
  have one := disk_le_half_square (by positivity : 0 < r*b/2)
  rw [show r*b/2/2=d*r by dsimp [d];ring] at one
  exact one.trans ((div_lt_iff₀ (positive r rp)).mp ratio).le

#print axioms disk_le_half_square
#print axioms disk_to_original_area_eventually_bounded
end KiwiLean.R404.Triangular.AreaAmplitude
end
