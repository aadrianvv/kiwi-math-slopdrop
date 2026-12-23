import KiwiLean.R404.Dec23GPSMixedOrigin
import KiwiLean.R404.Dec23GPSMarkedDyadic
import KiwiLean.R404.Dec23GPSMacroRadius

noncomputable section
open Real Set Function Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSLocal GPSMarks
open KiwiLean.R404.GPSScale

theorem mixed_origin_single_scale (A : ℝ) (A1 : 1≤A) (coef : 25*alpha^8≤A) (short : alpha^5≤2*A)
    (static : ∀i j,i+5<j→(siteLaw half).real (staticEvent (4*2^i) (2^(j-3)))≤A*((rowBase 2 alpha i)^i/(rowBase 2 alpha i)^j))
    (q : Bias) {R r c e L : ℝ} (rp : 0<R) (cp : 0<c) (rscale : c≤r/16) (room : 2≤c*R)
    (ep : 0<e) (ke : 1≤e*R) (tiny : e≤c/32)
    (rate : q.val*R^(3/4:ℝ)≤L) (small : L*c^(3/4:ℝ)*(2*A)^3≤gamma-1) :
    R^(5/4:ℝ)*originRisk (microRadius e R) (macroRadius r R) q≤
      (25*alpha^8*(2*A)^3/(gamma-1))*(4/c)*L*(2*e)^(1/2:ℝ) := by
  let k:=microRadius e R
  let j:=Nat.log 2 ⌊c*R⌋₊
  let K:=Nat.log 2 k
  obtain ⟨a1,_,ab,_⟩:=choices
  obtain ⟨cd,gain,eqg,g1⟩:=mixed_choices
  have ap : 0<alpha := zero_lt_one.trans_le a1
  have kp : 1≤k:=le_max_left _ _
  have ks : (k:ℝ)≤e*R := by
    calc (k:ℝ)=(max 1 (⌊e*R⌋₊:ℝ)) := by dsimp [k,microRadius];push_cast;rfl
         _ ≤ _ := max_le ke (Nat.floor_le (mul_nonneg ep.le rp.le))
  obtain ⟨kbin,separate,step,_,time,_⟩:=normalized_scales cp ep rp room kp ks tiny
  have clock : q.val*beta^j*(2*A)^3≤gamma-1 := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left time q.property.1) (by positivity)) ?_
    have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rate (Real.rpow_nonneg cp.le (3/4:ℝ))) (show 0≤(2*A)^3 by positivity)
    linarith only [h,small]
  rw [ab] at clock
  have dom : ∀{S T:ℕ},1≤S→S+1<T→∀w,wildcard 0 S T w (fun _=>false)→w∈staticEvent S T:=by
    intro S T one sep w h
    obtain ⟨σ,word⟩:=static_mixed_bound one sep h
    exact ⟨σ,by simpa only [show shiftConfig 0 w=w by funext z;simp [shiftConfig]] using word⟩
  have bound:=mixed_normalized staticEvent dom 2 alpha A half q (actual_finite_fee half q) (by norm_num) cd gain A1 coef short static j (by rw [←eqg];exact clock)
  have price:=finite_origin_half_power q (actual_finite_fee half q) A1 j K k kp kbin separate step bound
  have sub : 2^j≤macroRadius r R := by
    have one : 1≤⌊c*R⌋₊:=Nat.le_floor (by norm_num;linarith only [room])
    apply (Nat.pow_log_le_self _ (show ⌊c*R⌋₊≠0 by omega)).trans
    apply Nat.floor_mono
    calc c*R≤(r/16)*R := mul_le_mul_of_nonneg_right rscale rp.le
         _ = _ := by ring
  have mono : originRisk k (macroRadius r R) q≤originRisk k (2^j) q := by
    apply measureReal_mono
    · rintro u ⟨init,v,allowed,arm⟩;exact ⟨init,v,allowed,physical_mono (Nat.one_le_pow _ _ (by decide)) sub arm⟩
    · exact measure_ne_top _ _
  let D := 25*alpha^8*(2*A)^3/(gamma-1)
  have D0 : 0≤D := div_nonneg (by positivity) (sub_nonneg.mpr g1.le)
  exact (mul_le_mul_of_nonneg_left (mono.trans price) (by positivity : 0≤R^(5/4:ℝ))).trans
    (half_power_price cp ep rp room kp ks q.property.1 D0 rate)

theorem mixed_omitted_point_vanishes (A : ℝ) (A1 : 1≤A) (coef : 25*alpha^8≤A) (short : alpha^5≤2*A)
    (static : ∀i j,i+5<j→(siteLaw half).real (staticEvent (4*2^i) (2^(j-3)))≤A*((rowBase 2 alpha i)^i/(rowBase 2 alpha i)^j))
    (q : ℝ→Bias) {L : ℝ} (rate : ∀ᶠ R in atTop,(q R).val*R^(3/4:ℝ)≤L) :
    ∀r>0,∀b>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R in atTop,
      R^(5/4:ℝ)*originRisk (microRadius e R) (macroRadius r R) (q R)≤b := by
  intro r rp b bp
  obtain ⟨_,_,_,b1⟩:=mixed_choices
  obtain ⟨c,cp,cr,ct⟩:=small_constant (A:=L*(2*A)^3) (sub_pos.mpr b1) (show 0<r/16 by positivity)
  have small : L*c^(3/4:ℝ)*(2*A)^3≤gamma-1 := by linarith only [ct]
  let D:ℝ:=25*alpha^8*(2*A)^3/(gamma-1)*(4/c)*L
  have toZero : Tendsto (fun e:ℝ=>D*(2*e)^(1/2:ℝ)) (𝓝[>]0) (𝓝 0) := by
    have H : ContinuousAt (fun e:ℝ=>D*(2*e)^(1/2:ℝ)) 0 := by fun_prop (disch:=norm_num)
    have cv:=H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
    simpa [Real.zero_rpow (by norm_num : (1/2:ℝ)≠0)] using cv
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show 0<c/32 by positivity)).filter_mono nhdsWithin_le_nhds,
    toZero.eventually (eventually_lt_nhds bp)] with e ep tiny bound
  have pe : 0<e := ep
  filter_upwards [rate,eventually_ge_atTop (2/c),eventually_ge_atTop (1/e),eventually_gt_atTop (0:ℝ)] with R rq rc re rpos
  have hroom : 2≤c*R := by rw [mul_comm];exact (div_le_iff₀ cp).mp rc
  have hke : 1≤e*R := by rw [mul_comm];exact (div_le_iff₀ pe).mp re
  exact (mixed_origin_single_scale A A1 coef short static (q R) rpos cp cr.le hroom pe hke tiny.le rq small).trans bound.le
#print axioms mixed_omitted_point_vanishes
end KiwiLean.R404.Triangular.GPSPlane
