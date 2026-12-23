import KiwiLean.R404.Dec23PacketArmEnvelope
import KiwiLean.R404.Dec23SpatialTestCount
import KiwiLean.R404.Dec23GPSBumpExpectation
/-! Remove the expectation hypothesis in the CCK area calibration.
Weak convergence alone is asked of one ordinary, unrooted shell statistic.
The needed second moment is proved from the Bernoulli two-arm sum on the
physical testing cell; lower and upper scalar bounds are not assumed as a
replacement for an unknown normalization limit. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology Classical BigOperators

def averageSiteLaw (p:Icc (0:ℝ) 1) (a:ℝ) (A:Finset Site) (E:Set Config):ProbabilityMeasure ℝ:=
  (⟨siteLaw p,inferInstance⟩:ProbabilityMeasure Config).map (cellAverage a A E)

theorem mean_of_ordinary_site_law {p:ℕ→Icc (0:ℝ) 1} {a:ℕ→ℝ} {A:ℕ→Finset Site} {E:ℕ→Set Config} {M:ℝ} (M0:0≤M)
    (bounds:∀ᶠ n in atTop,0≤a n ∧ 0<(A n).card ∧ MeasurableSet (E n) ∧
        (∫ω,(cellAverage (a n) (A n) (E n) ω)^2 ∂(siteLaw (p n)))≤M)
    {ν:ProbabilityMeasure ℝ} (weak:Tendsto (fun n=>averageSiteLaw (p n) (a n) (A n) (E n)) atTop (𝓝 ν)):
    Tendsto (fun n=>a n*(siteLaw (p n)).real (E n)) atTop (𝓝 (∫x:ℝ,max 0 x ∂(ν:Measure ℝ))):=by
  let g:=fun x:ℝ=>max 0 x
  have gc:Continuous g:=continuous_const.max continuous_id
  have nn (x):0≤g x:=le_max_left _ _
  let Y:=fun n=>cellAverage (a n) (A n) (E n)
  have he (n:ℕ) (ap:0≤a n) (ω):g (Y n ω)=Y n ω:=max_eq_right (cellAverage_nonneg ap _ _ _)
  have sec:∀ᶠ n in atTop,GPSBump.Second (averageSiteLaw (p n) (a n) (A n) (E n):Measure ℝ) g M:=by
    filter_upwards [bounds] with n ⟨ap,_,me,H⟩
    have hm:=cellAverage_measurable (a n) (A n) me
    change Integrable (fun x=>g x^2) (Measure.map (Y n) (siteLaw (p n))) ∧ _
    have gm:=gc.measurable.pow_const 2
    refine ⟨(integrable_map_measure gm.aestronglyMeasurable hm.aemeasurable).mpr ?_,?_⟩
    · simpa only [Function.comp_def,he n ap,Y] using cellAverage_integrable_sq (p n) ap (A n) me
    · change ∫x,g x^2 ∂(Measure.map (Y n) (siteLaw (p n)))≤M
      rw [integral_map hm.aemeasurable gm.aestronglyMeasurable]
      simpa only [he n ap] using H
  refine (GPSBump.expected_of_second weak gc nn M0 sec).congr' ?_
  filter_upwards [bounds] with n ⟨ap,pos,me,_⟩
  have hm:=cellAverage_measurable (a n) (A n) me
  change (∫x,g x ∂(Measure.map (Y n) (siteLaw (p n))))=_
  rw [integral_map hm.aemeasurable gc.measurable.aestronglyMeasurable]
  simpa only [he n ap,Y] using cellAverage_integral (p n) (a n) (A n) pos me

private theorem cell_arm_scale {R k b den:ℝ} {t:ℕ} (center:Site) (rp:0<R) (kp:0<k) (bp:0<b) (dp:0<den) (tp:0<t)
    (lower:k≤R^armExponent*den) (size:b*R≤(t:ℝ)):
    den⁻¹/(reservoirCore center t).card*(t:ℝ)^volumeExponent≤(400/k)*b^(-armExponent):=by
  let A:=reservoirCore center t
  have Ac:0<(A.card:ℝ):=by dsimp only [A];rw [card_reservoirCore];positivity
  have tr:0<(t:ℝ):=Nat.cast_pos.mpr tp
  have rat:den⁻¹≤R^armExponent/k:=by rw [le_div_iff₀ kp,←div_eq_inv_mul,div_le_iff₀ dp];exact lower
  have tsq:(t:ℝ)^2≤400*(A.card:ℝ):=by
    have h:=reservoirCore_card_lower center t
    change (t:ℝ)^2≤400*((reservoirCore center t).card:ℝ)
    linarith only [h]
  have rex:(t:ℝ)^volumeExponent=(t:ℝ)^2*(t:ℝ)^(-armExponent):=by
    rw [←Real.rpow_two,←Real.rpow_add tr];norm_num [volumeExponent,armExponent]
  have cancel:R^armExponent*(t:ℝ)^(-armExponent)≤b^(-armExponent):=by
    calc _ ≤ R^armExponent*(b*R)^(-armExponent):=mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (mul_pos bp rp) size (by norm_num [armExponent])) (Real.rpow_nonneg rp.le _)
         _ = _:=by rw [Real.mul_rpow bp.le rp.le,Real.rpow_neg rp.le];field_simp [(Real.rpow_pos_of_pos rp _).ne']
  change den⁻¹/(A.card:ℝ)*(t:ℝ)^volumeExponent≤_
  calc _ ≤ (R^armExponent/k)/(A.card:ℝ)*((400*(A.card:ℝ))*(t:ℝ)^(-armExponent)):=by
             rw [rex]
             exact mul_le_mul (div_le_div_of_nonneg_right rat Ac.le)
               (mul_le_mul_of_nonneg_right tsq (Real.rpow_nonneg tr.le _)) (by positivity) (by positivity)
       _ = (400/k)*(R^armExponent*(t:ℝ)^(-armExponent)):=by field_simp [kp.ne',Ac.ne']
       _ ≤ _:=mul_le_mul_of_nonneg_left cancel (by positivity)

/-- Both normalization and positivity are identified from only the raw law
of the unmarked average at one finite annulus; in particular this statement
contains no assumed convergence of any one-arm probability ratio. -/
theorem critical_cck_calibration_of_shell_law {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) {R den:ℕ→ℝ} (large:Tendsto R atTop atTop)
    {u v b k K:ℝ} (up:0<u) (uv:u<v) (bp:0<b) (kp:0<k) (Kp:0<K) (t:ℕ→ℕ)
    (scales:∀ᶠ n in atTop, b*R n≤(t n:ℝ) ∧ 6*(t n:ℝ)≤u*R n)
    (packet:∀ᶠ n in atTop,k≤(R n)^armExponent*den n ∧ (R n)^armExponent*den n≤K)
    {ν:ProbabilityMeasure ℝ} (ordinary:Tendsto (fun n=>averageSiteLaw critical (den n)⁻¹ (reservoirCore 0 (t n))
         (euclideanVisibleBand (u*R n) (v*R n))) atTop (𝓝 ν)):
    ∃ C:ℝ,0<C ∧ Tendsto (fun n=>(R n)^armExponent*den n) atTop (𝓝 C):=by
  obtain ⟨U,l,Up,_,arms⟩:=critical_box_arms_from_disk_limit hc disk
  let B:=(400/k)*b^(-armExponent)
  let M:=coreSecondConstant U*B^2
  have M0:0≤M:=mul_nonneg (coreSecondConstant_pos U).le (sq_nonneg _)
  let E:=fun n=>euclideanVisibleBand (u*R n) (v*R n)
  have pos:∀ᶠ n in atTop,0<den n:=by
    filter_upwards [packet,large.eventually_gt_atTop (0:ℝ)] with n bound rp
    exact pos_of_mul_pos_right (kp.trans_le bound.1) (Real.rpow_nonneg rp.le _)
  have price:=mean_of_ordinary_site_law M0 (p:=fun _=>critical) (a:=fun n=>(den n)⁻¹)
        (A:=fun n=>reservoirCore 0 (t n)) (E:=E) (ν:=ν)
  have H:Tendsto (fun n=>(siteLaw critical).real (E n)/den n) atTop (𝓝 (∫x:ℝ,max 0 x ∂(ν:Measure ℝ))):=by
    simp_rw [div_eq_inv_mul]
    apply price _ ordinary
    filter_upwards [scales,packet,pos,large.eventually_gt_atTop (0:ℝ)] with n ⟨low,hi⟩ ⟨klo,_⟩ dp rp
    have tp:0<t n:=by exact_mod_cast (mul_pos bp rp).trans_le low
    have ap:0≤(den n)⁻¹:=(inv_pos.mpr dp).le
    have me:MeasurableSet (E n):=measurable_euclideanVisibleBand _ _
    have arm:E n⊆fullPlaneArm 0 (3*t n):=by
      rintro ω ⟨⟨y,hy,Y⟩,_⟩
      refine ⟨y,?_,mem_originCluster_iff_walk.mp hy⟩
      change 3*t n≤siteRadius (y-0)
      rw [sub_zero]
      exact_mod_cast (show (3:ℝ)*(t n:ℝ)≤(siteRadius y:ℝ) by linarith only [hi,Y,euclideanRadius_le_two_siteRadius y])
    have pre (x:Site) (r:ℕ) (hr:0<r) (_:r≤3*t n):(siteLaw critical).real (fullPlaneArm x r)≤U*(r:ℝ)^(-armExponent):=by
      rw [fullPlaneArm_measureReal_eq_origin,origin_fullPlaneArm_eq_radius hr];exact (arms _ hr).2
    refine ⟨ap,by rw [card_reservoirCore];positivity,me,?_⟩
    exact cellAverage_arm_second critical 0 Up.le ap tp me arm (cell_arm_scale 0 rp kp bp dp tp klo low) pre
  obtain ⟨mp,L⟩:=calibrate_unmarked_one_arm hc disk large up uv Kp pos (packet.mono fun _ h=>h.2) H
  exact ⟨_,div_pos (mul_pos (sub_pos.mpr (Real.rpow_lt_rpow_of_neg up uv (by norm_num [armExponent]))) hc) mp,L⟩

#print axioms mean_of_ordinary_site_law
#print axioms critical_cck_calibration_of_shell_law
end KiwiLean.R404.Triangular.RecordCross
end
