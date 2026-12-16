import KiwiLean.R199.HallConstant
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# R199 §4: elementary control of the integral profile

Write the first inclusion-exclusion integral of Granville–Soundararajan
as a sum over negative primes p > y after changing variables to v=y^t.
For the needed one-sided comparison the prime number theorem is not
necessary: integrating only up to 100p and using θ(v) ≤ (log 4)v
suffices. The resulting factor 7/5 (in place of 2+o(1)) still separates
the 1/3 threshold from the Hall–Montgomery endpoint.
-/

namespace KiwiLean.R199.GSProfile

open Finset Filter Real MeasureTheory
noncomputable section

/-- The scale used in the deduction of GS Corollary 1. -/
def scale (N : ℕ) : ℝ := exp ((log (N:ℝ)) ^ ((2:ℝ)/3))

def primeTerm (p v : ℝ) : ℝ := 2 * log p / (v * log v * Chebyshev.theta v)

def score (N : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, ∫ v in (p:ℝ)..(N:ℝ), primeTerm p v

private theorem log4_upper : log 4 ≤ (139:ℝ)/100 := by
  rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_two_lt_d9]

private theorem term_nonneg {p v : ℝ} (hp : 2 ≤ p) (hv : p ≤ v) :
    0 ≤ primeTerm p v := by
  have lp := log_nonneg (show 1 ≤ p by linarith)
  have lv := log_nonneg (show 1 ≤ v by linarith)
  have hθ := Chebyshev.theta_nonneg v
  have hv0 : 0 ≤ v := by linarith
  unfold primeTerm
  positivity

private theorem term_integrable {p a b : ℝ} (hp : 2 ≤ p) (ha : p ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (primeTerm p) volume a b := by
  apply AntitoneOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  intro x hx y _ hxy
  have hx2 := hp.trans (ha.trans hx.1)
  have hxp : 0 < x := by linarith
  have hlog := log_pos (show 1 < x by linarith)
  have ht := Chebyshev.theta_pos hx2
  have lp := log_nonneg (show 1 ≤ p by linarith)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul (mul_le_mul hxy (log_le_log hxp hxy) hlog.le (hxp.le.trans hxy))
      (Chebyshev.theta_mono hxy) ht.le
      (mul_nonneg (hxp.le.trans hxy) (hlog.le.trans (log_le_log hxp hxy))))

private theorem term_lower {p v : ℝ} (hp : 2 ≤ p) (hl : 10000 ≤ log p)
    (h₁ : p ≤ v) (h₂ : v ≤ 100*p) :
    (71:ℝ)/50 * (v^2)⁻¹ ≤ primeTerm p v := by
  have pp : 0 < p := by linarith
  have vp := pp.trans_le h₁
  have hp' : 0 < log p := by linarith
  have lv := hp'.trans_le (log_le_log pp h₁)
  have ht := Chebyshev.theta_pos (hp.trans h₁)
  have hv : log v ≤ 101/100 * log p := by
    have hh := log_le_log vp h₂
    rw [log_mul (by norm_num) pp.ne'] at hh
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 100 by norm_num)]
  have hu := (Chebyshev.theta_le_log4_mul_x vp.le).trans (mul_le_mul_of_nonneg_right
    log4_upper vp.le)
  unfold primeTerm
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : v * log v * Chebyshev.theta v ≤
      v * (101/100 * log p) * (139/100 * v) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hv vp.le) hu ht.le (by positivity)
  exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 71/50)).trans
    (by linarith [show (0:ℝ) ≤ log p * v^2 by positivity])

private theorem integrate_model {p : ℝ} (hp : 0 < p) :
    (7:ℝ)/5*p⁻¹ ≤ ∫ v in p..(100*p), (71:ℝ)/50 * (v^2)⁻¹ := by
  have hpos (v : ℝ) (hv : v ∈ Set.uIcc p (100*p)) : 0 < v := by
    rw [Set.uIcc_of_le (by linarith : p ≤ 100*p)] at hv
    exact hp.trans_le hv.1
  have hd (v : ℝ) (hv : v ∈ Set.uIcc p (100*p)) :
      HasDerivAt (fun x : ℝ => -x⁻¹) ((v^2)⁻¹) v := by
    simpa only [neg_neg,Pi.neg_def] using (hasDerivAt_inv (hpos v hv).ne').neg
  have hcont : ContinuousOn (fun x : ℝ => (x^2)⁻¹) (Set.uIcc p (100*p)) :=
    (continuous_id.pow 2).continuousOn.inv₀ (fun v hv => pow_ne_zero _ (hpos v hv).ne')
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  rw [mul_inv]
  linarith [inv_pos.mpr hp]

private theorem integral_lower {p x : ℝ} (hp : 2 ≤ p) (hl : 10000 ≤ log p) (hx : p ≤ x) :
    (7:ℝ)/5 * p⁻¹ ≤ (∫ v in p..x, primeTerm p v) + 140 / x := by
  have pp : 0 < p := by linarith
  have xp := pp.trans_le hx
  by_cases hh : 100*p ≤ x
  · have hp' : p ≤ 100*p := by linarith
    have hi := term_integrable hp le_rfl hp'
    have hcont : ContinuousOn (fun v : ℝ => (71:ℝ)/50 * (v^2)⁻¹) (Set.uIcc p (100*p)) := by
      rw [Set.uIcc_of_le hp']
      exact continuousOn_const.mul ((continuous_id.pow 2).continuousOn.inv₀ fun v hv =>
        pow_ne_zero _ (pp.trans_le hv.1).ne')
    have hlow := intervalIntegral.integral_mono_on hp' hcont.intervalIntegrable hi
      (fun v hv => term_lower hp hl hv.1 hv.2)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi (term_integrable hp hp' hh)]
    refine (integrate_model pp).trans (hlow.trans ?_)
    exact le_trans (le_add_of_nonneg_right (intervalIntegral.integral_nonneg hh
      (fun _ hv => term_nonneg hp (hp'.trans hv.1)))) (le_add_of_nonneg_right (by positivity))
  · apply le_trans _ (le_add_of_nonneg_left (intervalIntegral.integral_nonneg hx
      (fun _ hv => term_nonneg hp hv.1)))
    rw [← div_eq_mul_inv,div_le_div_iff₀ pp xp]
    linarith

theorem score_nonneg {N : ℕ} {P : Finset ℕ} (hP : P ⊆ Nat.primesLE N) :
    0 ≤ score N P := by
  refine sum_nonneg fun p hp => ?_
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE (hP hp)
  have hn : (p:ℝ) ≤ N := by exact_mod_cast Nat.le_of_mem_primesLE (hP hp)
  exact intervalIntegral.integral_nonneg hn (fun _ hv => term_nonneg h₂ hv.1)

/-- The first profile integral controls all negative primes above
the GS scale, uniformly in the sign. -/
theorem score_lower :
    ∀ᶠ N : ℕ in atTop, ∀ P ⊆ Nat.primesLE N, (∀ p ∈ P, scale N < (p:ℝ)) →
      (7:ℝ)/5 * mass P ≤ score N P + 1/150 := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := tendsto_log_atTop.comp hn
  have hs := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp hl
  have hc := hn.eventually (Chebyshev.eventually_primeCounting_le
    (by norm_num : (0:ℝ) < 1))
  filter_upwards [hc,hl.eventually (eventually_ge_atTop 100000),
    hs.eventually (eventually_ge_atTop 10000),eventually_gt_atTop 1] with N hN hlog hscale h1 P hP hb
  have hpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change 100000 ≤ log (N:ℝ) at hlog
  change 10000 ≤ (log (N:ℝ)) ^ ((2:ℝ)/3) at hscale
  have hprime (p : ℕ) (hp : p ∈ P) : 10000 ≤ log p := by
    have hh := log_le_log (exp_pos _) (hb p hp).le
    rw [log_exp] at hh
    exact hscale.trans hh
  have hcard : (P.card:ℝ) ≤ (N:ℝ)/21000 := by
    rw [Nat.floor_natCast] at hN
    refine (Nat.cast_le.mpr ((card_le_card hP).trans_eq
      (Nat.primesLE_card_eq_primeCounting _))).trans (hN.trans ?_)
    rw [div_le_div_iff₀ (by linarith : 0 < log (N:ℝ)) (by norm_num : (0:ℝ) < 21000)]
    nlinarith [mul_le_mul_of_nonneg_right log4_upper hpos.le,
      mul_le_mul_of_nonneg_left hlog hpos.le]
  have sum := sum_le_sum (s := P) (fun p hp => integral_lower
    (show (2:ℝ) ≤ p by exact_mod_cast Nat.two_le_of_mem_primesLE (hP hp))
    (hprime p hp) (show (p:ℝ) ≤ N by exact_mod_cast Nat.le_of_mem_primesLE (hP hp)))
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at sum
  apply sum.trans
  apply add_le_add_right
  rw [← mul_div_assoc,div_le_iff₀ hpos]
  linarith

end
end KiwiLean.R199.GSProfile
