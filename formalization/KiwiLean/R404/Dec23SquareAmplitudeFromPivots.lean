import KiwiLean.R404.Dec23PivotalAmplitudeRecovery
import KiwiLean.R404.Dec23PivotalPlaneTent
import KiwiLean.R404.Dec23PivotalFixedCircle
import KiwiLean.R404.Dec23EuclideanMaxRadius
/-! Disk-to-square sharp calibration using GPS's *unmarked fixed-annulus*
pivotal-measure observable. No domain-shape ratio, coupling comparison,
or square asymptotic is postulated. The stochastic prior is required only
for a single round annulus and a one-parameter family of fixed tests. -/
noncomputable section
open Real Set Filter MeasureTheory Function
open scoped Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.PivotalTest
open KiwiLean.R398.Arm Clock

def firstMoment (b R:ℝ) (bp:0<b) : ℝ :=
    (∑x∈box ⌊b*R⌋₊,bump b bp (mesh R x)*prob x R)/(R^2*fourArm R)

def ProbeConvergence : Prop := ∀b:ℝ,∀bp:0<b,b<1/8 → ∃a:ℝ,
    Tendsto (fun R=>firstMoment b R bp) atTop (𝓝 a)

private theorem choose_probe {d ε:ℝ} (ep:0<ε) :
    ∃b:ℝ,0<b ∧ b<1/8 ∧
      |d/(1+3*b)^(5/4:ℝ)-d|<ε/2 ∧ |d/(1-3*b)^(5/4:ℝ)-d|<ε/2 := by
  have inv:Tendsto (fun t:ℝ=>t⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have three:=inv.const_mul 3
  rw [mul_zero] at three
  have one:Tendsto (fun t:ℝ=>1+3*t⁻¹) atTop (𝓝 1):=by simpa only [add_zero] using tendsto_const_nhds.add three
  have two:Tendsto (fun t:ℝ=>1-3*t⁻¹) atTop (𝓝 1):=by simpa only [sub_zero] using tendsto_const_nhds.sub three
  have amp (w:ℝ→ℝ) (lim:Tendsto w atTop (𝓝 1)) :
      Tendsto (fun t=>d/(w t)^(5/4:ℝ)) atTop (𝓝 d) := by
    have p:=lim.rpow_const (p:=(5/4:ℝ)) (Or.inl one_ne_zero)
    rw [one_rpow] at p
    have h:Tendsto (fun q:ℝ=>d*((w q)^(5/4:ℝ))⁻¹) atTop (𝓝 (d*(1:ℝ)⁻¹)) := (p.inv₀ one_ne_zero).const_mul d
    simpa only [inv_one,mul_one,div_eq_mul_inv] using h
  have good:∀ᶠ t:ℝ in atTop,0<t ∧ t⁻¹<1/8 ∧
      |d/(1+3*t⁻¹)^(5/4:ℝ)-d|<ε/2 ∧ |d/(1-3*t⁻¹)^(5/4:ℝ)-d|<ε/2 := by
    filter_upwards [eventually_gt_atTop (0:ℝ),inv.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/8)),
      Metric.tendsto_nhds.mp (amp _ one) (ε/2) (half_pos ep),
      Metric.tendsto_nhds.mp (amp _ two) (ε/2) (half_pos ep)] with t tp small x y
    rw [Real.dist_eq] at x y
    exact ⟨tp,small,x,y⟩
  obtain ⟨t,tp,small,lo,hi⟩:=good.exists
  exact ⟨t⁻¹,inv_pos.mpr tp,small,lo,hi⟩

private theorem weighted_sandwich {b R:ℝ} (bp:0<b) (bsmall:b<1/8) (rp:0<R)
    (big:1 ≤ b*R) :
    let W:=∑x∈box ⌊b*R⌋₊,bump b bp (mesh R x)
    let V:=∑x∈box ⌊b*R⌋₊,bump b bp (mesh R x)*prob x R
    Clock.weight (diskExit ((1+3*b)*R))*W ≤ V ∧ V ≤ Clock.weight (diskExit ((1-3*b)*R))*W := by
  dsimp only
  rw [Finset.mul_sum,Finset.mul_sum]
  have L (x:Site) (hx:x∈box ⌊b*R⌋₊) : euclideanRadius x ≤ 2*(b*R) := by
    have bound: (siteRadius x:ℝ) ≤ b*R:=(Nat.le_floor_iff (mul_pos bp rp).le).mp (mem_box.mp hx)
    exact (euclideanRadius_le_two_siteRadius _).trans (mul_le_mul_of_nonneg_left bound (by norm_num))
  have h (x:Site) (hx:x∈box ⌊b*R⌋₊):
      Clock.weight (diskExit ((1+3*b)*R)) ≤ prob x R ∧ prob x R ≤ Clock.weight (diskExit ((1-3*b)*R)) := by
    have lx:=L x hx
    have br:3*b ≤ 1:=by linarith
    have cost:=mul_le_mul_of_nonneg_right br rp.le
    have deep:euclideanRadius x+1 ≤ R:=by linarith only [big,lx,cost]
    have p:=real_pivotal_sandwich deep
    refine ⟨le_trans (weight_mono ?_) p.1,le_trans p.2 (weight_mono ?_)⟩
    · intro v hv
      change R+euclideanRadius x ≤ euclideanRadius v
      nlinarith only [lx,show (1+3*b)*R ≤ euclideanRadius v from hv,mul_pos bp rp]
    intro v hv
    change (1-3*b)*R ≤ euclideanRadius v
    nlinarith only [lx,big,show R-euclideanRadius x-1 ≤ euclideanRadius v from hv]
  constructor
  · apply Finset.sum_le_sum
    intro x hx
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h x hx).1 (hat_mem bp _).1
  apply Finset.sum_le_sum
  intro x hx
  rw [mul_comm (Clock.weight _)]
  exact mul_le_mul_of_nonneg_left (h x hx).2 (hat_mem bp _).1

/-- The probability in the conclusion is the literal single-site arm
to the original physical square, not merely a comparable proxy. -/
theorem square_amplitude_from_expected_pivotal {T:ℝ→Set Site} {C d:ℝ}
    (disk:DiskInput T C d) (gps:ProbeConvergence) :
    ∃c:ℝ,0<c ∧ Sharp fourArm c := by
  let g (R:ℝ):=fourArm R*R^(5/4:ℝ)
  let l:ℝ:=d/(2:ℝ)^(5/4:ℝ)/2
  have dp:=disk.positive
  have lp:0<l:=by dsimp only [l];positivity
  have bounds:∀ᶠ R in atTop,g R∈Icc l (d+1) := by
    filter_upwards [disk.control,eventually_ge_atTop (1:ℝ)] with R h rp
    simpa only [g,l,Set.mem_Icc,fourArm_eq rp] using h.2
  obtain ⟨c,range,lim⟩:=PivotalCalibration.of_convergent_probes dp lp bounds (by
    intro ε ep
    obtain ⟨b,bp,small,below,above⟩:=choose_probe (d:=d) ep
    obtain ⟨a,ma⟩:=gps b bp small
    have hvol:=volume_limit bp
    have vp:0<(4/3:ℝ)*b^2:=by positivity
    let m (R:ℝ):=firstMoment b R bp/bumpVolume b R bp
    refine ⟨m,a/(4/3*b^2),ma.div hvol vp.ne',?_⟩
    have pos:0<1+3*b:=by positivity
    have pos':0<1-3*b:=by linarith
    have low:=disk.center.dilate pos
    have high:=disk.center.dilate pos'
    have dil:Tendsto (fun R:ℝ=>b*R) atTop atTop:=(tendsto_const_mul_atTop_of_pos bp).mpr tendsto_id
    filter_upwards [eventually_gt_atTop (0:ℝ),bounds,hvol.eventually (eventually_gt_nhds vp),
      dil.eventually (eventually_ge_atTop (1:ℝ)),Metric.tendsto_nhds.mp low (ε/2) (half_pos ep),
      Metric.tendsto_nhds.mp high (ε/2) (half_pos ep)] with R rp bd vol big nearlo nearhi
    rw [Real.dist_eq] at nearlo nearhi
    have lownear: |Clock.weight (diskExit ((1+3*b)*R))*R^(5/4:ℝ)-d|<ε :=
      (abs_sub_le _ (d/(1+3*b)^(5/4:ℝ)) _).trans_lt ((add_lt_add nearlo below).trans_eq (add_halves ε))
    have highnear: |Clock.weight (diskExit ((1-3*b)*R))*R^(5/4:ℝ)-d|<ε :=
      (abs_sub_le _ (d/(1-3*b)^(5/4:ℝ)) _).trans_lt ((add_lt_add nearhi above).trans_eq (add_halves ε))
    let W:=∑x∈box ⌊b*R⌋₊,bump b bp (mesh R x)
    let V:=∑x∈box ⌊b*R⌋₊,bump b bp (mesh R x)*prob x R
    have Wp:0<W:=by have h:0*(R^2)<W:=(lt_div_iff₀ (sq_pos_of_pos rp)).mp (show 0<W/R^2 from vol);simpa only [zero_mul] using h
    have gp:=lp.trans_le bd.1
    have power:=rpow_pos_of_pos rp (5/4:ℝ)
    have arm:0<fourArm R:=pos_of_mul_pos_left (show 0<fourArm R*R^(5/4:ℝ) from gp) power.le
    have eq: g R*m R=V/W*R^(5/4:ℝ) := by
      change fourArm R*R^(5/4:ℝ)*(V/(R^2*fourArm R)/(W/R^2))=_
      field_simp [arm.ne',Wp.ne',rp.ne']
    obtain ⟨hh,jj⟩:=weighted_sandwich bp small rp big
    have lower:Clock.weight (diskExit ((1+3*b)*R)) ≤ V/W:=(le_div_iff₀ Wp).mpr hh
    have upper:V/W ≤ Clock.weight (diskExit ((1-3*b)*R)) :=(div_le_iff₀ Wp).mpr jj
    rw [eq,abs_lt]
    exact ⟨by linarith only [(abs_lt.mp lownear).1,mul_le_mul_of_nonneg_right lower power.le],
      by linarith only [(abs_lt.mp highnear).2,mul_le_mul_of_nonneg_right upper power.le]⟩)
  exact ⟨c,lp.trans_le range.1,lim⟩

#print axioms weighted_sandwich
#print axioms square_amplitude_from_expected_pivotal
end KiwiLean.R404.Triangular.PivotalTest