import KiwiLean.R404.RingOpenPivotalBounds
/-! Calibration from ONE countable shrinking sequence of actual open windows. Boundedness/positivity of the unknown square prefactor follows from disk comparability; no prescribed continuum pivotal intensity or shape ratio. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalTest
open Real Set Filter MeasureTheory KiwiLean.R398.Arm Clock
open scoped ENNReal Topology BigOperators Classical
theorem square_from_open_windows {T:ℝ→Set Site}{C d:ℝ}(disk:DiskInput T C d)
    (b:ℕ→ℝ)(bp:∀j,0<b j)(bz:Tendsto b atTop (𝓝 0))
    (gps:∀j,∃a:ℝ,Tendsto (openMean (b j)) atTop (𝓝 a)):
    ∃c:ℝ,0<c ∧ Sharp fourArm c:=by
 let g(R:ℝ):=fourArm R*R^(5/4:ℝ)
 let l:=d/(2:ℝ)^(5/4:ℝ)/2
 have dp:=disk.positive
 have lp:0<l:=by dsimp only [l];positivity
 have bounds:∀ᶠ R in atTop,g R∈Icc l (d+1):=by
   filter_upwards [disk.control,eventually_ge_atTop (1:ℝ)] with R h rp
   simpa only [g,l,Set.mem_Icc,fourArm_eq rp] using h.2
 obtain ⟨c,range,lim⟩:=PivotalCalibration.of_convergent_probes dp lp bounds (by
   intro ε ep
   have p1:Tendsto (fun j=>1+3*b j) atTop (𝓝 1):=by simpa only [mul_zero,add_zero] using tendsto_const_nhds.add (bz.const_mul 3)
   have m1:Tendsto (fun j=>1-3*b j) atTop (𝓝 1):=by simpa only [mul_zero,sub_zero] using tendsto_const_nhds.sub (bz.const_mul 3)
   have invpow {f:ℕ→ℝ}(lim:Tendsto f atTop (𝓝 1)):Tendsto (fun j=>d/(f j)^(5/4:ℝ)) atTop (𝓝 d):=by
     have H:=lim.rpow_const (p:=(5/4:ℝ)) (Or.inl one_ne_zero)
     rw [one_rpow] at H
     have h:Tendsto (fun q:ℕ=>d*((f q)^(5/4:ℝ))⁻¹) atTop (𝓝 (d*(1:ℝ)⁻¹)) := (H.inv₀ one_ne_zero).const_mul d
     simpa only [inv_one,mul_one,div_eq_mul_inv] using h
   have sel:∀ᶠ j in atTop,b j<1/8 ∧ |d/(1+3*b j)^(5/4:ℝ)-d|<ε/2 ∧ |d/(1-3*b j)^(5/4:ℝ)-d|<ε/2:=by
     filter_upwards [bz.eventually (eventually_lt_nhds (by norm_num:(0:ℝ)<1/8)),
       Metric.tendsto_nhds.mp (invpow p1) _ (half_pos ep),
       Metric.tendsto_nhds.mp (invpow m1) _ (half_pos ep)] with j hs hj hk
     exact ⟨hs,hj,hk⟩
   obtain ⟨j,small,below,above⟩:=sel.exists
   set u:=b j
   have up:0<u:=bp j
   obtain ⟨a,ma⟩:=gps j
   have hvol:=open_count_density up
   have vp:0<4*u^2:=by positivity
   let D (R:ℝ):=openSitesAt (u*R)
   let m (R:ℝ):=openMean u R/((D R).card/R^2:ℝ)
   refine ⟨m,a/(4*u^2),ma.div hvol vp.ne',?_⟩
   have pos:0<1+3*u:=by positivity
   have pos':0<1-3*u:=by linarith
   have low:=disk.center.dilate pos
   have high:=disk.center.dilate pos'
   have dil:Tendsto (fun R:ℝ=>u*R) atTop atTop:=(tendsto_const_mul_atTop_of_pos up).mpr tendsto_id
   filter_upwards [eventually_gt_atTop (0:ℝ),bounds,hvol.eventually (eventually_gt_nhds vp),
     dil.eventually (eventually_ge_atTop (1:ℝ)),Metric.tendsto_nhds.mp low _ (half_pos ep),
     Metric.tendsto_nhds.mp high _ (half_pos ep)] with R rp bd vol big nearlo nearhi
   rw [Real.dist_eq] at nearlo nearhi
   have lownear: |Clock.weight (diskExit ((1+3*u)*R))*R^(5/4:ℝ)-d|<ε :=
     (abs_sub_le _ (d/(1+3*u)^(5/4:ℝ)) _).trans_lt ((add_lt_add nearlo below).trans_eq (add_halves ε))
   have highnear: |Clock.weight (diskExit ((1-3*u)*R))*R^(5/4:ℝ)-d|<ε :=
     (abs_sub_le _ (d/(1-3*u)^(5/4:ℝ)) _).trans_lt ((add_lt_add nearhi above).trans_eq (add_halves ε))
   let W:ℝ:=(D R).card
   let V:=∑x∈D R,prob x R
   have Wp:0<W:=by have h:0*R^2<W:=(lt_div_iff₀ (sq_pos_of_pos rp)).mp (show 0<W/R^2 from vol);simpa only [zero_mul] using h
   have gp:=lp.trans_le bd.1
   have power:=rpow_pos_of_pos rp (5/4:ℝ)
   have arm:0<fourArm R:=pos_of_mul_pos_left (show 0<fourArm R*R^(5/4:ℝ) from gp) power.le
   have eq:g R*m R=V/W*R^(5/4:ℝ):=by
     change fourArm R*R^(5/4:ℝ)*(V/(R^2*fourArm R)/(W/R^2))=_
     field_simp [arm.ne', Wp.ne',rp.ne']
   obtain ⟨hl,hu⟩:=open_sum_sandwich up small rp big
   have lower:Clock.weight (diskExit ((1+3*u)*R))≤V/W:=(le_div_iff₀ Wp).mpr hl
   have upper:V/W≤Clock.weight (diskExit ((1-3*u)*R)):=(div_le_iff₀ Wp).mpr hu
   rw [eq,abs_lt]
   exact ⟨by linarith only [(abs_lt.mp lownear).1,mul_le_mul_of_nonneg_right lower power.le],
     by linarith only [(abs_lt.mp highnear).2,mul_le_mul_of_nonneg_right upper power.le]⟩)
 exact ⟨c,lp.trans_le range.1,lim⟩
#print axioms square_from_open_windows
end KiwiLean.R404.Triangular.PivotalTest
