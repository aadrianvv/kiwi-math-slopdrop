module

public import KiwiLean.P16a.DenseFirst
public import KiwiLean.P16a.Quantile

/-! A uniform lower bound up to the transition scale. Quantiles handle
bounded ratios U/J, and a single sufficiently large level handles the rest. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Real Topology
open scoped Nat.Prime

/-- The factor is absolute and works simultaneously for the full range of t. -/
theorem global_dense_uniform :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (n:ℝ)/2 →
      let U := log ((n:ℝ)/t)
      let J := log (log n)
      U ≤ √(log n*J) → c * max J (U/log (2+U/J)) ≤ (f (π n+t) n:ℝ) := by
  obtain ⟨D,hD,hs⟩ := dense_first_uniform (1/2) (by norm_num)
  have hd : 0 < D := by linarith
  let c := 1/(8*D)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1/4 := (div_le_iff₀ (by positivity : 0 < 8*D)).mpr (by linarith)
  refine ⟨c,hc,?_⟩
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hη : (0:ℝ) < 1/2 := by norm_num
  filter_upwards [hs,quantile hd hη,quantile_typical hη hη (by norm_num),
    hL.eventually_gt_atTop 0,(tendsto_log_atTop.comp hL).eventually_ge_atTop 4]
    with n hs' hq hty hl hj
  intro t ht ht' U J hu
  change 0 < log n at hl
  change 4 ≤ J at hj
  have hJ : 0 < J := by linarith
  have htn : t ≤ n := Nat.cast_le (α := ℝ) |>.mp (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ht₀ := Nat.cast_pos (α := ℝ) |>.mpr ht
  have hn₀ := Nat.cast_pos (α := ℝ) |>.mpr (ht.trans htn)
  have hU : 0 ≤ U := log_nonneg ((one_le_div ht₀).mpr (Nat.cast_le.mpr htn))
  rcases le_total (D*J) U with h | h
  · have hratio : 1 < U/J := lt_of_lt_of_le (by linarith : 1 < D) ((le_div_iff₀ hJ).mpr h)
    have hlog := log_pos hratio
    have h₁ : J ≤ U/log (U/J) := by
      rw [le_div_iff₀ hlog,mul_comm]
      apply (le_div_iff₀ hJ).mp
      linarith only [log_le_sub_one_of_pos (zero_lt_one.trans hratio)]
    have h₂ : U/log (2+U/J) ≤ U/log (U/J) :=
      div_le_div_of_nonneg_left hU hlog
        (log_le_log (zero_lt_one.trans hratio) (le_add_of_nonneg_left (by norm_num)))
    exact (mul_le_mul (by linarith only [hc'] : c ≤ 1-1/2) (max_le h₁ h₂)
      (hJ.le.trans (le_max_left ..)) (by norm_num)).trans (hs' t ht htn h hu)
  have hmin : (n:ℝ)/(log n)^D ≤ t := by
    rw [div_le_iff₀ (rpow_pos_of_pos hl _),mul_comm,← div_le_iff₀ ht₀]
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_rpow hl]
    exact h
  have htη : (t:ℝ) ≤ (1-1/2)*n := by linarith only [ht']
  rw [show (1-1/2)*log (log n) = log (log n)/2 by ring] at hty
  have hr : J/2 ≤ (omegaQuantile n t:ℝ) :=
    quantile_typical_bound ht htn (Nat.cast_le.mp (htη.trans hty))
  have hf : J/4 ≤ (f (π n+t) n:ℝ) := by
    have hn : omegaQuantile n t ≤ f (π n+t) n + 1 := by
      have := (hq t hmin htη).1
      omega
    have hh := Nat.cast_le (α := ℝ) |>.mpr hn
    rw [Nat.cast_add,Nat.cast_one] at hh
    linarith only [hj,hr,hh]
  have hden : 1/2 ≤ log (2+U/J) := by
    have h₂ := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    exact le_trans (by linarith only [h₂] : 1/2 ≤ log 2)
      (log_le_log (by norm_num) (le_add_of_nonneg_right (div_nonneg hU hJ.le)))
  have hb : max J (U/log (2+U/J)) ≤ 2*D*J := by
    refine max_le (le_mul_of_one_le_left hJ.le (by linarith only [hD])) ?_
    exact (div_le_div_of_nonneg_left hU hη hden).trans (by linarith only [h])
  refine (mul_le_mul_of_nonneg_left hb hc.le).trans (le_trans ?_ hf)
  unfold c
  exact le_of_eq (by field_simp; norm_num)

/-- In particular, this covers every sublinear excess when the deficit
does not exceed the cube root of the logarithm. -/
theorem global_dense_lower {t : ℕ → ℕ} (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ t n ≤ n)
    (hk : Tendsto (fun n : ℕ => (t n:ℝ)/n) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let U := log ((n:ℝ)/t n)
      let J := log (log n)
      U ≤ (log n)^((1:ℝ)/3) → c * max J (U/log (2+U/J)) ≤ (f (π n+t n) n:ℝ) := by
  obtain ⟨c,hc,h⟩ := global_dense_uniform
  refine ⟨c,hc,?_⟩
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht,h,hk.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    hL.eventually_ge_atTop 1,(tendsto_log_atTop.comp hL).eventually_ge_atTop 1]
    with n ht' hh hs hl hj U J hu
  change 1 ≤ log n at hl
  change 1 ≤ J at hj
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (ht'.1.trans ht'.2)
  have hhalf : (t n:ℝ) ≤ (n:ℝ)/2 := by linarith only [(div_lt_iff₀ hn).mp hs]
  apply hh (t n) ht'.1 hhalf
  refine hu.trans (le_trans ?_ (sqrt_le_sqrt (le_mul_of_one_le_right
    (zero_le_one.trans hl) hj)))
  rw [sqrt_eq_rpow]
  exact rpow_le_rpow_of_exponent_le hl (by norm_num)

end KiwiLean.P16a
