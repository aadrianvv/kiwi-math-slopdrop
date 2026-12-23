import KiwiLean.S0012.InnovationMoments
import KiwiLean.S0012.PopulationL1

/-! The actual additive martingale has summable L¹ increments as soon as the
offspring has finite N(log(1+N))². Truncate at a^n, 1<a<m, so Young's
inequality at scale sqrt(m*a)^n gives a geometric low part and the integrated
high part costs at most a constant times n^-2. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

variable (ν : Measure ℕ) [IsProbabilityMeasure ν] {m : ℝ} (hm : 1<m) (hν : offspringMean ν=ENNReal.ofReal m)
  (hI : Integrable (fun k : ℕ => (k:ℝ)) ν) (hM : ∫ k : ℕ, (k:ℝ) ∂ν=m)

include hm hν in
theorem centered_obs_integrable (n : ℕ) {g : ℕ→ℝ} (hg : ∀ k,0≤g k) (hgI : Integrable g ν) :
    Integrable (levelObs (center ν g) n) (gw ν) := by
  have hm' : 0≤m := by linarith
  let e := ∫ k,g k ∂ν
  have he : 0≤e := integral_nonneg hg
  have a := (levelObs_nn_mean ν hm' hν n hg hgI).1
  have b := (levelObs_nn_mean ν hm' hν n (fun _ : ℕ=>he) (integrable_const e)).1
  have E : levelObs (center ν g) n = levelObs g n -levelObs (fun _=>e) n := by
    funext T; simp [center,levelObs,e,Finset.sum_sub_distrib]
  rw [E]; exact a.sub b

include hm hI hM in
theorem increment_decomp (n : ℕ) {K : ℝ} (hK : 0≤K) (T : Tree) :
    increment m n T = (levelObs (center ν (lowOffspring K)) n T + levelObs (center ν (highOffspring K)) n T)/m^(n+1) := by
  have H (k : ℕ) : lowOffspring K k + highOffspring K k=(k:ℝ) := by simp [highOffspring]
  have hi := (low_memLp ν hK).integrable (by norm_num)
  have he : (∫ k,lowOffspring K k ∂ν)+(∫ k,highOffspring K k ∂ν)=m := by
    rw [←integral_add hi (high_integrable ν hK hI)]; simpa only [H] using hM
  have C (k : ℕ) : center ν (lowOffspring K) k + center ν (highOffspring K) k = (k:ℝ)-m := by
    unfold center; linarith [H k]
  have hs : levelObs (center ν (lowOffspring K)) n T + levelObs (center ν (highOffspring K)) n T =
      (generation T (n+1):ℝ) - (generation T n:ℝ)*m := by
    rw [generation_children]
    simp only [levelObs,←Finset.sum_add_distrib,C,Finset.sum_sub_distrib,Nat.cast_sum,Finset.sum_const,nsmul_eq_mul,generation]
  unfold increment population
  rw [hs,pow_succ]; field_simp [show m≠0 by linarith]

include hm hν hI hM in
theorem increment_norm_bound (n : ℕ) {K t : ℝ} (hK : 0≤K) (ht : 0<t) :
    (∫ T, ‖increment m n T‖ ∂gw ν) ≤
      ((m^n*K*m+t^2)/(2*t)+2*m^n*(∫ k,highOffspring K k ∂ν)) / m^(n+1) := by
  let L := levelObs (center ν (lowOffspring K)) n
  let H := levelObs (center ν (highOffspring K)) n
  have hm' : 0<m := by linarith
  have hL : Integrable L (gw ν) := centered_obs_integrable ν hm hν n (fun k=>(low_bounds K hK k).1) ((low_memLp ν hK).integrable (by norm_num))
  have hH : Integrable H (gw ν) := centered_obs_integrable ν hm hν n (fun k=>(high_bounds K hK k).1) (high_integrable ν hK hI)
  have hb (T : Tree) : ‖increment m n T‖ ≤ (‖L T‖+‖H T‖)/m^(n+1) := by
    rw [increment_decomp ν hm hI hM n hK T,norm_div,show ‖m^(n+1)‖=m^(n+1) by rw [Real.norm_eq_abs,abs_of_pos (pow_pos hm' _)]]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) (pow_nonneg hm'.le _)
  apply (integral_mono (increment_integrable ν hm' hν n).norm ((hL.norm.add hH.norm).div_const _) hb).trans
  rw [integral_div]
  simp only [Pi.add_apply]
  rw [integral_add hL.norm hH.norm]
  exact div_le_div_of_nonneg_right (add_le_add (low_innovation ν hm' hν n hK ht hI hM)
    (high_innovation ν hm' hν n hK hI)) (pow_nonneg hm'.le _)

include hm hν hI hM in
theorem increments_summable_log_square
    (hlog : Integrable (fun k : ℕ => (k:ℝ)*(Real.log (1+(k:ℝ)))^2) ν) :
    Summable (fun n => ∫ T, ‖increment m n T‖ ∂gw ν) := by
  let a := (1+m)/2
  let b := Real.sqrt (m*a)
  let r := b/m
  let H := ∫ k, (k:ℝ)*(Real.log (1+(k:ℝ)))^2 ∂ν
  have hm' : 0<m := by linarith
  have ha : 1<a := by dsimp [a]; linarith
  have hb : 0<b := Real.sqrt_pos.mpr (mul_pos hm' (by linarith))
  have hb2 : b^2=m*a := Real.sq_sqrt (by positivity)
  have ham : a<m := by dsimp [a];linarith
  have hr : r<1 := (div_lt_one hm').mpr ((sq_lt_sq₀ hb.le hm'.le).mp (by nlinarith [mul_lt_mul_of_pos_left ham hm']))
  have hla := Real.log_pos ha
  have hs := mixed_increment_summable (C:=(m+1)/(2*m)) (D:=2*H/(m*(Real.log a)^2)) (div_nonneg hb.le hm'.le) hr
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))]
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have ht := increment_norm_bound ν hm hν hI hM n (K:=a^n) (t:=b^n) (pow_nonneg (by linarith) n) (pow_pos hb n)
  have htail := high_tail_bound ν (one_lt_pow₀ ha (Nat.ne_of_gt hn)) hI hlog
  rw [Real.log_pow] at htail
  have h1 : (∫ k,highOffspring (a^n) k ∂ν) ≤ H/((n:ℝ)*Real.log a)^2 :=
    (le_div_iff₀ (sq_pos_of_pos (mul_pos hn' hla))).mpr htail
  have hbpow : (b^n)^2 = m^n*a^n := by rw [←pow_mul,Nat.mul_comm,pow_mul,hb2,mul_pow]
  apply ht.trans
  calc
    _ ≤ ((m^n*a^n*m+(b^n)^2)/(2*b^n)+2*m^n*(H/((n:ℝ)*Real.log a)^2))/m^(n+1) := by gcongr
    _ = _ := by
      change _=(m+1)/(2*m)*(b/m)^n+(2*H/(m*(Real.log a)^2))*(1/(n:ℝ)^2)
      rw [←hbpow,pow_succ,div_pow]; field_simp [hm'.ne',hb.ne',hla.ne',hn'.ne']; ring

#print axioms increments_summable_log_square
end
end KiwiLean.S0012
