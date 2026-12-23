import KiwiLean.R404.Dec23GPSContinuousScales
import KiwiLean.R404.Dec23GPSOriginRiskShells
import KiwiLean.R404.Dec23GPSInitialPrice

/-! Scale-correct physical omitted-pivotal bound on the actual mesh.
The discrete spatial sum, not a GPS trajectory premise, supplies the
vanishing cutoff factor ε^(3/4). The only percolation hypotheses are
a static critical arm estimate and the established order of the clock. -/
noncomputable section
open Real Set Function Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSLocal GPSMarks GPSQuad
open KiwiLean.R404.GPSScale

theorem origin_single_scale (A : ℝ) (A1 : 1≤A) (coef : 25*alpha^8≤A) (short : alpha^5≤2*A)
    (static : ∀i j,i+5<j→(siteLaw half).real (staticEvent (4*2^i) (2^(j-3)))≤A*(alpha^i/alpha^j))
    (q : Bias) {R r c e L : ℝ} (rp : 0<R) (cp : 0<c) (rscale : c≤r/16) (room : 2≤c*R)
    (ep : 0<e) (ke : 1≤e*R) (tiny : e≤c/32)
    (rate : q.val*R^(3/4:ℝ)≤L) (small : L*c^(3/4:ℝ)*(2*A)^3≤beta-1) :
    R^(5/4:ℝ)*originRisk (microRadius e R) (macroRadius r R) q≤
      (25*alpha^8*(2*A)^3/(beta-1))*(4/c)^(5/4:ℝ)*L*(2*e)^(3/4:ℝ) := by
  let k:=microRadius e R
  let j:=Nat.log 2 ⌊c*R⌋₊
  let K:=Nat.log 2 k
  obtain ⟨a1,a4,ab,b1⟩:=choices
  have ap : 0<alpha := zero_lt_one.trans_le a1
  have kp : 1≤k:=le_max_left _ _
  have ks : (k:ℝ)≤e*R := by
    calc (k:ℝ)=(max 1 (⌊e*R⌋₊:ℝ)) := by dsimp [k,microRadius];push_cast;rfl
         _ ≤ _ := max_le ke (Nat.floor_le (mul_nonneg ep.le rp.le))
  obtain ⟨kbin,separate,step,outer,time,eps⟩:=normalized_scales cp ep rp room kp ks tiny
  have clock : q.val*beta^j*(2*A)^3≤beta-1 := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left time q.property.1) (by positivity)) ?_
    have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rate (Real.rpow_nonneg cp.le (3/4:ℝ))) (show 0≤(2*A)^3 by positivity)
    linarith only [h,small]
  rw [ab] at clock
  have bound:=marked_normalized_bound alpha A half q a1 a4 A1 coef short static j clock
  have price:=raw_origin_dyadic alpha A a1 a4 q j K k kp kbin separate step bound
  rw [←ab] at price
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
  let D := 25*alpha^8*(2*A)^3/(beta-1)
  have D0 : 0≤D := div_nonneg (by positivity) (sub_nonneg.mpr b1.le)
  calc
    _ ≤ R^(5/4:ℝ)*(25*alpha^8*q.val*(1/alpha^j)*(2*A)^3*(beta^(K+1)/(beta-1))) :=
      mul_le_mul_of_nonneg_left (mono.trans price) (by positivity)
    _ = D*(R^(5/4:ℝ)/alpha^j)*q.val*beta^(K+1) := by dsimp [D];ring
    _ ≤ D*(4/c)^(5/4:ℝ)*q.val*((2*e)^(3/4:ℝ)*R^(3/4:ℝ)) := by
      gcongr <;> first | exact outer | exact eps | exact q.property.1 | exact D0 | positivity
    _ ≤ _ := by
      have h:=mul_le_mul_of_nonneg_left rate (mul_nonneg (mul_nonneg D0 (Real.rpow_nonneg (by positivity : 0≤4/c) (5/4:ℝ))) (Real.rpow_nonneg (by positivity : 0≤2*e) (3/4:ℝ)))
      dsimp only [D] at h ⊢
      linarith only [h]

theorem omitted_point_vanishes (A : ℝ) (A1 : 1≤A) (coef : 25*alpha^8≤A) (short : alpha^5≤2*A)
    (static : ∀i j,i+5<j→(siteLaw half).real (staticEvent (4*2^i) (2^(j-3)))≤A*(alpha^i/alpha^j))
    (q : ℝ→Bias) {L : ℝ} (rate : ∀ᶠ R in atTop,(q R).val*R^(3/4:ℝ)≤L) :
    ∀r>0,∀b>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R in atTop,
      R^(5/4:ℝ)*originRisk (microRadius e R) (macroRadius r R) (q R)≤b := by
  intro r rp b bp
  obtain ⟨a1,_,_,b1⟩:=choices
  obtain ⟨c,cp,cr,ct⟩:=small_constant (A:=L*(2*A)^3) (sub_pos.mpr b1) (show 0<r/16 by positivity)
  have small : L*c^(3/4:ℝ)*(2*A)^3≤beta-1 := by linarith only [ct]
  let D:ℝ:=25*alpha^8*(2*A)^3/(beta-1)*(4/c)^(5/4:ℝ)*L
  have toZero : Tendsto (fun e:ℝ=>D*(2*e)^(3/4:ℝ)) (𝓝[>]0) (𝓝 0) := by
    have H : ContinuousAt (fun e:ℝ=>D*(2*e)^(3/4:ℝ)) 0 := by fun_prop (disch:=norm_num)
    have cv:=H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
    simpa [Real.zero_rpow (by norm_num : (3/4:ℝ)≠0)] using cv
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show 0<c/32 by positivity)).filter_mono nhdsWithin_le_nhds,
    toZero.eventually (eventually_lt_nhds bp)] with e ep tiny bound
  have pe : 0<e := ep
  filter_upwards [rate,eventually_ge_atTop (2/c),eventually_ge_atTop (1/e),eventually_gt_atTop (0:ℝ)] with R rq rc re rpos
  have hroom : 2≤c*R := by rw [mul_comm];exact (div_le_iff₀ cp).mp rc
  have hke : 1≤e*R := by rw [mul_comm];exact (div_le_iff₀ pe).mp re
  exact (origin_single_scale A A1 coef short static (q R) rpos cp cr.le hroom pe hke tiny.le rq small).trans bound.le
/-- Entire signed window, tested in the literal compact hereditary quad
metric. No quantitative marked-environment estimate occurs among the inputs. -/
theorem signed_window_of_static (A : ℝ) (A1 : 1≤A) (coef : 25*alpha^8≤A) (short : alpha^5≤2*A)
    (static : ∀i j,i+5<j→(siteLaw half).real (staticEvent (4*2^i) (2^(j-3)))≤A*(alpha^i/alpha^j))
    (d : Set (Quad Plane)) (hd : Dense d) {δ : ℝ} (dp : 0<δ)
    {T M : ℝ} (non : 0≤T) (M0 : 0≤M) {rate : ℝ→ℝ} (rate0 : ∀R,0≤rate R)
    (rate_bound : ∀ᶠ R in atTop,rate R*R^(3/4:ℝ)≤M)
    (keep : ℝ→ℝ→Config→Set Site) (meas : ∀e R i, MeasurableSet {w | i∈keep e R w})
    (includes : ∀e>0, ∀ᶠ R in atTop, ∀i w, physicalArms i (microRadius e R) w → i∈keep e R w) :
    ∀ε>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R in atTop,∀rp:0<R,
      markLaw.real {m|∃s∈Icc (-T) T, δ≤dist (encode R rp (process (rate R) (rate0 R) m s))
        (encode R rp (signedCut (rate R) (rate0 R) (keep e R) m s))}≤ε := by
  apply window_of_one_point d hd dp non M0 rate0 rate_bound keep meas includes
  apply omitted_point_vanishes A A1 coef short static (L:=T*M)
  filter_upwards [rate_bound,eventually_ge_atTop (0:ℝ)] with R h R0
  have P : (activatedBias (rate R) T (rate0 R) non).val≤T*rate R := by
    change 1-Real.exp (-(rate R*T))≤_
    linarith only [Real.add_one_le_exp (-(rate R*T))]
  exact (mul_le_mul_of_nonneg_right P (Real.rpow_nonneg R0 _)).trans (by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left h non)
#print axioms signed_window_of_static
#print axioms omitted_point_vanishes
end KiwiLean.R404.Triangular.GPSPlane
