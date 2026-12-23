import KiwiLean.S0012.ActualGoodStar
import Mathlib.Analysis.SpecificLimits.Normed

/-! Quadratic entropy of the actual successful stars. Charging rank n
against the *next* depth budget makes the bound valid at intermediate
prefixes without any lower bound on the actual route length. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

def clockSize (n : ℕ) : ℝ := (n:ℝ)+2

theorem clockSize_pos (n : ℕ) : 0<clockSize n := by unfold clockSize;positivity
theorem clockSize_atTop : Tendsto clockSize atTop atTop :=
  (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)
theorem clock_inv : Tendsto (fun n=>1/clockSize n) atTop (𝓝 0) :=
  clockSize_atTop.const_div_atTop 1
theorem clock_inv_sq : Tendsto (fun n=>1/(clockSize n)^2) atTop (𝓝 0) := by
  simpa only [div_pow,one_pow,zero_pow (by decide : 2≠0)] using clock_inv.pow 2

theorem shift_clock (k : ℕ) :
    Tendsto (fun n=>clockSize (n+k)/clockSize n) atTop (𝓝 1) := by
  have H := (tendsto_const_nhds (x:=(1:ℝ))).add (clockSize_atTop.const_div_atTop (k:ℝ))
  simp only [add_zero] at H
  refine H.congr' (Eventually.of_forall (fun n=>?_))
  dsimp [clockSize];push_cast;field_simp [show (n:ℝ)+2≠0 by positivity];ring

theorem log_success_rate : Tendsto (fun n=>Real.log (successProb n)/clockSize n^2) atTop (𝓝 0) := by
  have hratio := cappedAverage_tendsto.div_const baseMean
  rw [div_self baseMean_pos.ne'] at hratio
  have hlog := (Real.continuousAt_log (x:=(1:ℝ)) one_ne_zero).tendsto.comp hratio
  change Tendsto (fun n=>Real.log (cappedAverage n/baseMean)) atTop (𝓝 (Real.log 1)) at hlog
  rw [Real.log_one] at hlog
  let c:=Real.log (2*baseMean)
  let l:=Real.log (1/2:ℝ)
  have hlo : Tendsto (fun n=>l*(1/clockSize n)-c*(1/(clockSize n)^2)+Real.log (cappedAverage n/baseMean)) atTop (𝓝 0) := by
    simpa only [mul_zero,sub_zero,add_zero] using ((clock_inv.const_mul l).sub (clock_inv_sq.const_mul c)).add hlog
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [successProb_ge_relative,cappedAverage_tendsto.eventually_const_lt baseMean_pos] with n H ha
    have hr:=div_pos ha baseMean_pos
    have hW:=weight_pos n
    have hd:=clockSize_pos n
    have hm:=mul_pos (by norm_num : (0:ℝ)<2) baseMean_pos
    have he:=Real.log_le_log (mul_pos (div_pos hW hm) (pow_pos hr _)) H
    rw [Real.log_mul (div_pos hW hm).ne' (pow_pos hr _).ne',Real.log_div hW.ne' hm.ne',Real.log_pow] at he
    have hew : Real.log (weight n)=clockSize n*l := by simp [weight,clockSize,l,Real.log_pow]
    rw [hew] at he
    have hs : (((n+2)^2:ℕ):ℝ)=clockSize n^2 := by simp [clockSize]
    rw [hs] at he
    apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
    calc
      _ = clockSize n*l-c+clockSize n^2*Real.log (cappedAverage n/baseMean) := by field_simp [hd.ne']
      _ ≤ _ := he
  · filter_upwards [successProb_eventually_pos] with n hp
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp.le (successProb_le_one n)) (sq_nonneg _)

theorem log_markerDegree (n : ℕ) : Real.log (markerDegree n:ℝ)=clockSize n^2*Real.log 2 := by
  simp [markerDegree,Real.log_pow,clockSize]

theorem log_expected_rate :
    Tendsto (fun n=>Real.log (expectedChildren n)/clockSize n^2) atTop (𝓝 (Real.log 2)) := by
  have H := (log_success_rate.comp (tendsto_add_atTop_nat 1)).mul ((shift_clock 1).pow 2)
  have Q := (tendsto_const_nhds (x:=Real.log (2:ℝ))).add H
  simp only [one_pow,mul_one,add_zero] at Q
  refine Q.congr' ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually successProb_eventually_pos] with n h
  have hD : 0<(markerDegree n:ℝ) := by exact_mod_cast (show 0<markerDegree n by linarith [markerDegree_ge n])
  have hw:=clockSize_pos n;have hv:=clockSize_pos (n+1)
  simp only [Function.comp_apply,expectedChildren,Real.log_mul hD.ne' h.ne',log_markerDegree]
  field_simp [hw.ne',hv.ne']

theorem expected_exponential : ∀ᶠ n in atTop,(2:ℝ)^n ≤ expectedChildren n := by
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [log_expected_rate.eventually_const_lt (show Real.log 2/2<Real.log 2 by linarith),
    (tendsto_add_atTop_nat 1).eventually successProb_eventually_pos] with n H hp
  have hd : 0<(markerDegree n:ℝ) := by exact_mod_cast (show 0<markerDegree n by linarith [markerDegree_ge n])
  apply (Real.log_le_log_iff (pow_pos (by norm_num : (0:ℝ)<2) n) (mul_pos hd hp)).mp
  rw [Real.log_pow]
  change (n:ℝ)*Real.log 2 ≤ Real.log (expectedChildren n)
  have hw : (n:ℝ)≤(clockSize n)^2/2 := by unfold clockSize;nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
  nlinarith [mul_le_mul_of_nonneg_right hw hl.le,(lt_div_iff₀ (sq_pos_of_pos (clockSize_pos n))).mp H]

theorem summable_star_loss : Summable (fun n=>4/expectedChildren n) := by
  have H := (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_left 4
  apply H.of_norm_bounded_eventually_nat
  filter_upwards [expected_exponential] with n h
  have h2 := pow_pos (by norm_num : (0:ℝ)<2) n
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (by norm_num) (h2.le.trans h)),div_pow,one_pow,mul_one_div]
  exact div_le_div_of_nonneg_left (by norm_num) h2 h

theorem floor_star_large : ∀ᶠ n in atTop,
    expectedChildren n/4≤(minimumChildren n:ℝ) ∧ (minimumChildren n:ℝ)≤expectedChildren n ∧ 0<minimumChildren n := by
  filter_upwards [expected_exponential,eventually_ge_atTop 2] with n h hn
  have h4 : 4≤expectedChildren n := by
    calc (4:ℝ) = 2^2 := by norm_num
         _ ≤ 2^n := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hn
         _ ≤ _ := h
  have hL:=Nat.lt_floor_add_one (expectedChildren n/2)
  have hU:=Nat.floor_le (show 0≤expectedChildren n/2 by linarith)
  change _≤(⌊expectedChildren n/2⌋₊:ℝ) ∧ (⌊expectedChildren n/2⌋₊:ℝ)≤_ ∧ 0<⌊expectedChildren n/2⌋₊
  refine ⟨by linarith,by linarith,?_⟩
  exact_mod_cast (show (0:ℝ)<(⌊expectedChildren n/2⌋₊:ℝ) by linarith)

theorem log_minimum_rate :
    Tendsto (fun n=>Real.log (minimumChildren n:ℝ)/clockSize n^2) atTop (𝓝 (Real.log 2)) := by
  have h := log_expected_rate.sub (clock_inv_sq.const_mul (Real.log 4))
  simp only [mul_zero,sub_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h log_expected_rate
  · filter_upwards [floor_star_large,expected_exponential] with n H he
    have hp := lt_of_lt_of_le (pow_pos (by norm_num : (0:ℝ)<2) n) he
    have hh := Real.log_le_log (div_pos hp (by norm_num : (0:ℝ)<4)) H.1
    rw [Real.log_div hp.ne' (by norm_num)] at hh
    simpa only [sub_div,mul_one_div] using div_le_div_of_nonneg_right hh (sq_nonneg (clockSize n))
  · filter_upwards [floor_star_large] with n H
    exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast H.2.2) H.2.1) (sq_nonneg _)

theorem shifted_entropy_budget {a : ℝ} (ha : 0<a) (h : a<Real.log baseMean) :
    ∀ᶠ n in atTop, a*(1+(entropyDepth (n+2):ℝ)) ≤ Real.log (minimumChildren n:ℝ) := by
  let b := Real.log 2/Real.log baseMean
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0<b := div_pos hl log_baseMean_pos
  have hab : a*b<Real.log 2 := by
    calc
      a*b < Real.log baseMean*b := mul_lt_mul_of_pos_right h hb
      _ = Real.log 2 := by dsimp [b];field_simp [log_baseMean_pos.ne']
  have hscale := (clock_inv_sq.add (((shift_clock 2).pow 2).mul_const b)).const_mul a
  simp only [one_pow,one_mul,zero_add] at hscale
  filter_upwards [hscale.eventually_lt log_minimum_rate hab] with n H
  have hc:=Nat.floor_le (div_nonneg (Real.log_natCast_nonneg _) log_baseMean_pos.le : 0≤Real.log (markerDegree (n+2):ℝ)/Real.log baseMean)
  change (entropyDepth (n+2):ℝ)≤Real.log (markerDegree (n+2):ℝ)/Real.log baseMean at hc
  rw [log_markerDegree] at hc
  have hn := clockSize_pos n
  have he : a*(1+clockSize (n+2)^2*b) < Real.log (minimumChildren n:ℝ) := by
    have hx := (lt_div_iff₀ (sq_pos_of_pos hn)).mp H
    convert hx using 1
    field_simp [hn.ne']
  exact (mul_le_mul_of_nonneg_left (add_le_add_right (by simpa only [b,mul_div_assoc] using hc) 1) ha.le).trans he.le

#print axioms log_minimum_rate
#print axioms summable_star_loss
#print axioms shifted_entropy_budget
end
end KiwiLean.S0012
