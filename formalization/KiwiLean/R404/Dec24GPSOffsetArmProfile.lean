import KiwiLean.R404.Dec24GPSMovingDiskRadius
import KiwiLean.R404.Dec24GPSRecenteredDiskDomain
import KiwiLean.R398.ArmNormalize

/-! Continuum calibration in a disk for every *moving observed vertex*,
not just its centre. Rounding error may be o(R), not merely bounded in
lattice units. The limit is a deterministic function of the Euclidean
offset and the universal one-arm amplitude, with no law or interface
normalization to identify. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric KiwiLean.R398.Arm
open scoped Topology

private theorem crad_pos_ball {c : ℂ} (inside : ‖c‖<1) : 0<crad (ball c 1) := by
  apply (sub_pos.mpr inside).trans_le (crad_bounds (R:=1+‖c‖) (sub_pos.mpr inside) ?_ ?_).1
  · intro w hw
    change dist w 0<1-‖c‖ at hw
    change dist w c<1
    have H:=dist_triangle w 0 c
    rw [dist_zero_left] at H
    linarith
  · intro w hw
    change dist w c<1 at hw
    change dist w 0≤1+‖c‖
    have H:=dist_triangle w c 0
    rw [dist_zero_right c] at H
    linarith

theorem moving_radius_ratio {c : ℂ} (inside : ‖c‖<1) (r : ℕ→ℝ) (o : ℕ→ℂ)
    (grow : Tendsto r atTop atTop)
    (err : Tendsto (fun j=>dist ((r j:ℂ)*c) (o j)/r j) atTop (𝓝 0)) :
    Tendsto (fun j=>radius (gpsCenterDisk (o j) (r j))/r j) atTop (𝓝 (crad (ball c 1))) := by
  let d:=fun j=>dist ((r j:ℂ)*c) (o j)
  let e:=fun j=>(d j+2)/(1-‖c‖)
  let t:=crad (ball c 1)
  have σ0 : 0<1-‖c‖:=sub_pos.mpr inside
  have two : Tendsto (fun j=>2/r j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using (tendsto_inv_atTop_zero.comp grow).const_mul (2:ℝ)
  have le : Tendsto (fun j=>e j/r j) atTop (𝓝 0) := by
    have H:=((err.add two).div_const (1-‖c‖))
    rw [add_zero,zero_div] at H
    apply H.congr
    intro j
    dsimp only [e,d]
    ring
  have bnd : Tendsto (fun j=>e j/r j*t) atTop (𝓝 0) := by simpa only [zero_mul] using le.mul_const t
  rw [Metric.tendsto_nhds]
  intro ε ε0
  filter_upwards [grow.eventually_gt_atTop 0,le.eventually (gt_mem_nhds zero_lt_one),
    bnd.eventually (gt_mem_nhds ε0)] with j jp s u
  have step : e j<r j := by simpa only [one_mul] using (div_lt_iff₀ jp).mp s
  have H := moving_disk_radius_error (δ:=d j) inside (le_refl _) step
  change |radius (gpsCenterDisk (o j) (r j)) - r j*t| ≤ e j*t at H
  rw [Real.dist_eq]
  calc |radius (gpsCenterDisk (o j) (r j))/r j-crad (ball c 1)| =
      |radius (gpsCenterDisk (o j) (r j))-r j*t|/r j := by
        rw [show radius (gpsCenterDisk (o j) (r j))/r j-crad (ball c 1) = (radius (gpsCenterDisk (o j) (r j))-r j*t)/r j by dsimp only [t];field_simp,abs_div,abs_of_pos jp]
       _ ≤ e j*t/r j := div_le_div_of_nonneg_right H jp.le
       _ = e j/r j*t := by ring
       _ < ε := u

theorem offset_arm_profile {a η : ℝ} (pη : 0<η) (sup : UniformPrefactor a η)
    {c : ℂ} (inside : ‖c‖<1) (r : ℕ→ℝ) (q : ℕ→Site)
    (rp : ∀j,0<r j) (grow : Tendsto r atTop atTop)
    (orig : ∀j,0∈gpsCenterDisk (center (q j)) (r j))
    (err : Tendsto (fun j=>dist ((r j:ℂ)*c) (center (q j))/r j) atTop (𝓝 0)) :
    Tendsto (fun j=>(r j)^armExponent * armProb (gpsCenterDisk (center (q j)) (r j))) atTop
      (𝓝 (a/(crad (ball c 1))^armExponent)) := by
  let U:=fun j=>gpsCenterDisk (center (q j)) (r j)
  let t:=crad (ball c 1)
  have tp : 0<t:=crad_pos_ball inside
  have eq:=moving_radius_ratio inside r (fun j=>center (q j)) grow err
  have above : ∀ᶠ j in atTop,t/2<radius (U j)/r j := eq.eventually (lt_mem_nhds (by dsimp only [t] at *;linarith))
  have large : Tendsto (fun j=>radius (U j)) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro L
    filter_upwards [grow.eventually_ge_atTop (L/(t/2)),above] with j hj ja
    have hprod:= (div_le_iff₀ (by linarith : 0<t/2)).mp hj
    have hrad:= (lt_div_iff₀ (rp j)).mp ja
    linarith only [hprod,hrad,show t/2*r j = r j*(t/2) by ring]
  obtain ⟨K,R0,_,bd⟩:=sup
  have G : Tendsto (fun j=>weight (U j)) atTop (𝓝 a) := by
    have decay : Tendsto (fun j=>K*(radius (U j))^(-η)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,mul_zero] using ((tendsto_rpow_neg_atTop pη).comp large).const_mul K
    rw [Metric.tendsto_nhds]
    intro ε ε0
    filter_upwards [large.eventually_ge_atTop R0,decay.eventually (gt_mem_nhds ε0)] with j j0 jε
    exact (bd _ (lattice_circle_is_domain (rp j).le (orig j)) j0).trans_lt jε
  have pow:=eq.rpow_const (p:=armExponent) (Or.inl tp.ne')
  apply (G.div pow (Real.rpow_pos_of_pos tp _).ne').congr'
  filter_upwards [large.eventually_gt_atTop 0] with j jp
  change ((radius (U j))^armExponent * armProb (U j)) /
      (radius (U j)/r j)^armExponent = (r j)^armExponent * armProb (U j)
  rw [Real.div_rpow jp.le (rp j).le]
  field_simp [(Real.rpow_pos_of_pos jp armExponent).ne',(Real.rpow_pos_of_pos (rp j) armExponent).ne']

#print axioms offset_arm_profile
end KiwiLean.R404.Triangular.RecordCross
end
