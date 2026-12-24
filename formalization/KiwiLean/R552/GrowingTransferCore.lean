import KiwiLean.R552.GrowingTransferArc
import KiwiLean.R552.GrowingTransferOuter
import KiwiLean.R552.TiltVarianceGap

/-! # A strict coefficient comparison at the reference tilt

Given the elementary scalar conditions, any logarithmic discrepancy
at least an inverse power of the defect forces strict inequality of
the original matching coefficients. All degree/block dependence is
through the defect and the actual reference variance bound.
-/

set_option autoImplicit false

open Set Finset Filter Polynomial
open scoped BigOperators Classical Topology
noncomputable section
namespace KiwiLean.R552

theorem bernoulliVariance_nonneg {P : Multiset ℝ} (hP : validRates P) :
    0 ≤ bernoulliVariance P := by
  unfold bernoulliVariance
  refine Multiset.sum_nonneg fun c hc => ?_
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hc
  exact mul_nonneg (hP p hp).1 (sub_nonneg.mpr (hP p hp).2)

private theorem active_central_atom (q : Multiset ℝ) (hq : ∀ a ∈ q, 0 < a)
    {x t : ℝ} (hx : 0 < x) (ht : 1 ≤ t) {k : ℕ} (hk : 0 < k) (hkM : k ≤ q.card)
    (hMean : tiltedMean q x = k) (hV : tiltedVariance q x ≤ t^64) :
    transferCentralConstant/t^32 ≤ (bernoulliPGF (tiltedRates q x)).coeff k := by
  let Q := tiltedRates q x
  have ht₀ : 0 < t := by linarith only [ht]
  have hQ (p : ℝ) (hp : p ∈ Q) : 0 < p ∧ p < 1 := by
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hp
    exact ⟨bernoulliParam_pos (hq a ha) hx,bernoulliParam_lt_one (hq a ha).le hx.le⟩
  have hQk : k ≤ Q.card := by simpa only [Q,tiltedRates,Multiset.card_map] using hkM
  have hAtom := bernoulliPGF_centralAtom hQ hk hQk hMean
  have H : Real.sqrt (tiltedVariance q x) ≤ t^32 := (Real.sqrt_le_iff).mpr
    ⟨by positivity,by simpa only [← pow_mul,show (32:ℕ)*2=64 by norm_num] using hV⟩
  have H1 : 1 ≤ t^32 := one_le_pow₀ ht
  have hDen : 2*(2+Real.sqrt (tiltedVariance q x)) ≤ 6*t^32 := by linarith only [H,H1]
  refine le_trans ?_ hAtom
  unfold transferCentralConstant
  rw [div_div]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hDen

theorem rateGap_tilted_coeff_strict (p q : Multiset ℝ)
    (hp : ∀ a ∈ p, 0 ≤ a) (hq₀ : ∀ a ∈ q, 0 < a) (hcard : p.card=q.card)
    {x t : ℝ} (hx : 0 < x) {A : ℕ} (ht : AdmissibleTransfer A t)
    {k : ℕ} (hk : 0 < k) (hkM : k ≤ q.card) (hMean : tiltedMean q x = k)
    (hVlow : t^64/72 ≤ tiltedVariance q x) (hVhi : tiltedVariance q x ≤ t^64)
    (hVacQ : tiltedVacancies q x ≤ t^64)
    (hD : ∀ y > 0, 0 ≤ logRateGap p q y)
    (hmon : MonotoneOn (logRateGap p q) (Ici 0))
    (hM : ∀ y > 0, tiltedMean p y ≤ tiltedMean q y)
    (hMin : 1/t^A ≤ logRateGap p q x) :
    Real.exp (-logRateGap p q x)*(bernoulliPGF (tiltedRates p x)).coeff k <
      (bernoulliPGF (tiltedRates q x)).coeff k := by
  let P := tiltedRates p x
  let Q := tiltedRates q x
  let D := logRateGap p q x
  let r := Real.exp (-D)
  have ht₀ : 0 < t := by linarith only [ht.one_le]
  have hD₀ : 0 ≤ D := hD x hx
  have hr : 0 < r := Real.exp_pos _
  have hq (a : ℝ) (ha : a ∈ q) : 0 ≤ a := (hq₀ a ha).le
  have hP : validRates P := validRates_tiltedRates p hp hx.le
  have hQ : validRates Q := validRates_tiltedRates q hq hx.le
  have hAtom := active_central_atom q hq₀ hx ht.one_le hk hkM hMean hVhi
  by_cases hUpper : D ≤ t
  swap
  · have Hr : r ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith only [hUpper])
    calc
      _ ≤ r*1 := mul_le_mul_of_nonneg_left (bernoulliPGF_coeff_le_one hP k) hr.le
      _ = r := mul_one r
      _ ≤ _ := Hr
      _ < _ := ht.exp_small
      _ ≤ _ := hAtom
  have hVarP : 0 ≤ tiltedVariance p x := bernoulliVariance_nonneg hP
  have hVarQ : 0 ≤ tiltedVariance q x := bernoulliVariance_nonneg hQ
  have hVar : tiltedVariance q x/2 ≤ tiltedVariance p x := by
    by_contra! hsmall
    have H := tiltedVariance_le_half_forces_gap p q hp hq hx hD hM hVarQ hVarP hsmall.le
    have H' := mul_le_mul_of_nonneg_right hVlow (sq_nonneg (Real.log (4/3)))
    have HH : transferVarianceConstant*t^64 ≤ D := by
      dsimp [transferVarianceConstant]
      linarith only [H,H']
    have hv := mul_lt_mul_of_pos_right ht.variance_large ht₀
    rw [one_mul,mul_assoc,← pow_succ] at hv
    exact (not_lt_of_ge hUpper) (hv.trans_le HH)
  have hVP : t^64/144 ≤ bernoulliVariance P := by
    change t^64/144 ≤ tiltedVariance p x
    linarith only [hVar,hVlow]
  have hVQ : t^64/144 ≤ bernoulliVariance Q := by
    change t^64/144 ≤ tiltedVariance q x
    linarith only [hVlow,show 0 ≤ t^64 by positivity]
  have Hvac := tiltedVacancies_le_gap p q hcard hp hq hx (hD _ (by positivity))
  have ht64 : t ≤ t^64 := by
    have H : 1 ≤ t^63 := one_le_pow₀ ht.one_le
    rw [show (64:ℕ)=63+1 by norm_num,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right H ht₀.le]
  have hVac : tiltedVacancies p x+tiltedVacancies q x ≤ transferVacancyConstant*t^64 := by
    have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
    have H := div_le_div_of_nonneg_right (hUpper.trans ht64) hlog.le
    unfold transferVacancyConstant
    rw [add_mul,← div_eq_inv_mul]
    linarith only [Hvac,H,hVacQ]
  have hρ : 0 ≤ transferRadius t := by dsimp [transferRadius]; positivity
  have hρπ : transferRadius t ≤ Real.pi := ht.radius_le.trans (min_le_right _ _)
  have hTail₀ : 0 ≤ transferTail t := by dsimp [transferTail]; positivity
  apply bernoulli_coeff_lt_of_arc P Q k hρ hρπ hTail₀
  · intro θ hθ
    exact vacancyLog_short_arc p q hp hq hcard hx ht hD hmon hVac hMin hUpper hθ
  · intro θ hθ hθ'
    exact transfer_outer_bound ht.one_le hD₀ hVP hVQ hθ hθ'
  · exact transfer_budget ht hMin hUpper hAtom

#print axioms rateGap_tilted_coeff_strict

end KiwiLean.R552

