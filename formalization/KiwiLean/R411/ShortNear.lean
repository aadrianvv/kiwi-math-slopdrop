import KiwiLean.R411.ShortParameters

/-! # The initial stationary region after the enlarged endpoint interval -/
namespace KiwiLean.R411.Short
open NearLarge Central Backward Real

variable {n k r : ℕ} {d B β t : ℝ}

theorem close_exp (hr : 4 ≤ r) (hd : lower r ≤ d) (hb : 0 < B)
    (ht : B*d < t) (hβ : (r:ℝ)-1 ≤ β*B) :
    Real.exp (-(β-1/t)*(B*d)) ≤ 2.719*(1/(1+lower r))^(r-1) := by
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 0 ≤ lower r := by unfold lower; positivity
  have ht0 : 0 < t := lt_of_le_of_lt (mul_nonneg hb.le (hq.trans hd)) ht
  have he : -(β-1/t)*(B*d) ≤ 1 + ((r-1:ℕ):ℝ)*(-lower r) := by
    have H := (div_lt_one ht0).mpr ht
    have hs := mul_le_mul hβ hd hq (by linarith : 0 ≤ β*B)
    rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
    rw [div_eq_mul_inv] at H
    rw [one_div]
    linarith
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_neg,←one_div]
  refine mul_le_mul (by linarith [Real.exp_one_lt_d9]) ?_ (by positivity) (by norm_num)
  exact pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (lower r)])) _

theorem close_residual (hr : 4 ≤ r) (hd : lower r ≤ d) (hu : d ≤ 1)
    (hb : B ≤ (1+((r:ℝ)-1)/151)*r) :
    B*(1+d)*(1-d)^(r-1) / ((r:ℝ)*(r-1:ℝ)) ≤
      (1+((r:ℝ)-1)/151)*(1-(lower r)^2)*(1-lower r)^(r-2)/(r-1:ℝ) := by
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 0 ≤ lower r := by unfold lower; positivity
  have hr0 : 0 < r := by omega
  have hs : (0:ℝ) < (r:ℝ)-1 := by linarith
  let c := 1+((r:ℝ)-1)/151
  have hc : 0 ≤ c := by unfold c; linarith
  calc
    _ ≤ c*r*(1+d)*(1-d)^(r-1) / ((r:ℝ)*(r-1:ℝ)) := by
      have hh : 0 ≤ 1-d := by linarith
      have hh' : 0 ≤ 1+d := by linarith
      gcongr
    _ = c*(1-d^2)*(1-d)^(r-2)/(r-1:ℝ) := by
      rw [show r-1 = r-2+1 by omega,pow_succ]
      field_simp
      ring
    _ ≤ _ := by
      have ha : 0 ≤ 1-d := by linarith
      have hh : 0 ≤ 1-(lower r)^2 := by nlinarith
      change _ ≤ c*(1-(lower r)^2)*(1-lower r)^(r-2)/(r-1:ℝ)
      gcongr

theorem near_estimate (hn : 100 ≤ n) (hl : 4 ≤ n-k) (hu : n-k ≤ 25) :
    NearEstimate n k (0.39*0.84^(n-k)) := by
  intro u i Y t data low
  obtain ⟨P⟩ := data.expansion
  have hm := data.before_mean
  have hp := data.lower.trans hm
  let d := radius n k
  have hd : 0 ≤ d := by unfold d radius; positivity
  have q := P.near_bound i data.least data.mean (by omega) (by positivity)
    (by exact_mod_cast (show 0 < n-k by omega)) (mul_nonneg hp.le hd) low data.lower hm
    (fun j => data.near.trans_le (data.least j)) data.upper data.stationary
  have plus : scale n k + scale n k*d = scale n k*(1+d) := by ring
  have minus : scale n k - scale n k*d = scale n k*(1-d) := by ring
  rw [data.reciprocal,plus,minus,mul_div_mul_left _ _ hp.ne',mul_div_cancel_left₀ _ hp.ne',
    Nat.cast_sub (show 1 ≤ n-k by omega), Nat.cast_one] at q
  obtain ⟨hd0,hd1⟩ := radius_bounds hn hl hu
  obtain ⟨_,hb,hβ,_⟩ := scale_bounds hn hl hu
  have hh : 100 ≤ (k:ℝ) + ((n-k:ℕ):ℝ) := by
    exact_mod_cast (show 100 ≤ k+(n-k) by omega)
  have hr : ((n-k:ℕ):ℝ) ≤ 25 := by exact_mod_cast hu
  refine q.trans (le_trans ?_ (close_cost hl hu))
  refine add_le_add (mul_le_mul ?_ (close_exp hl hd0 hp (low.trans_lt data.near) hβ)
    (by positivity) (div_nonneg (by norm_num) (by linarith)))
    ((min_le_right _ _).trans (close_residual hl hd0 hd1 hb))
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

#print axioms near_estimate
end KiwiLean.R411.Short
