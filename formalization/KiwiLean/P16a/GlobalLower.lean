module
public import KiwiLean.P16a.GlobalMiddle
public import KiwiLean.P16a.GlobalDense
public import KiwiLean.P16a.GlobalExponential
public import KiwiLean.P16a.GlobalRange

@[expose] public section
namespace KiwiLean.P16a
open Filter Real Asymptotics
open scoped Nat.Prime
noncomputable section

/-- Shift the excess by log n before evaluating the polynomial envelope. -/
def shiftedExponent (n t : ℕ) : ℝ :=
  log n * B (min 1 ((log t + log (log n))/log n))

def globalScale (n t : ℕ) : ℝ :=
  let J := log (log n)
  let U := log ((n:ℝ)/t)
  let d := shiftedExponent n t
  max (max J (U/log (2+U/J))) (exp d/(1+d))

private lemma global_large {L J U d : ℝ} (hl : 1 ≤ L) (hj : 0 < J) (hj' : J ≤ L)
    (hu : 0 ≤ U) (hu' : U ≤ L) (h : L ≤ exp d/(1+d)) :
    max (max J (U/log (2+U/J))) (exp d/(1+d)) ≤ 2*(exp d/(1+d)) := by
  have hp : (1:ℝ)/2 < log (2+U/J) := lt_of_lt_of_le
    (by linarith [log_two_gt_d9] : (1:ℝ)/2 < log 2)
    (log_le_log (by norm_num) (le_add_of_nonneg_right (by positivity)))
  refine max_le (max_le (by linarith) ?_) (by linarith)
  apply (div_le_iff₀ (by linarith : 0 < log (2+U/J))).mpr
  nlinarith [mul_le_mul_of_nonneg_left hp.le (by linarith : 0 ≤ 2*(exp d/(1+d)))]

theorem global_lower_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (n:ℝ)/2 →
      globalScale n t ≤ C * f (π n+t) n := by
  obtain ⟨c,hc,hd⟩ := global_dense_uniform
  let C := 1/c + 100 + 2*exp 1100
  have hc' : 1/c ≤ C := by unfold C; linarith [exp_pos 1100]
  have hc'' : 100 ≤ C := by unfold C; linarith [exp_pos 1100,one_div_pos.mpr hc]
  have hce : 2*exp 1100 ≤ C := by unfold C; linarith [one_div_pos.mpr hc]
  refine ⟨C,by positivity,?_⟩
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hd,global_middle,global_range,global_exponential,hL.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp hL).eventually_ge_atTop (exp 1)] with n hf hm hr he hl hj t ht ht'
  change 1 ≤ log n at hl
  change exp 1 ≤ log (log n) at hj
  have hp : (0:ℝ) < log n := by linarith
  have hJ : 1 ≤ log (log n) := (one_le_exp_iff.mpr zero_le_one).trans hj
  have htn : t ≤ n := Nat.cast_le.mp (ht'.trans (half_le_self (by positivity)))
  have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ht₀ := zero_lt_one.trans_le ht₁
  have ht₂ : (t:ℝ) ≤ n := by exact_mod_cast htn
  have hz : (0:ℝ) ≤ f (π n+t) n := by positivity
  let U := log ((n:ℝ)/t)
  let d := shiftedExponent n t
  have hd₀ : 0 ≤ d := mul_nonneg hp.le (B_nonneg _)
  have he' : log (log n)/2 ≤ d → 2*(exp d/(1+d)) ≤ C * f (π n+t) n := by
    intro h
    exact (mul_le_mul_of_nonneg_left (he t ht h) (by norm_num : (0:ℝ) ≤ 2)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hce hz)
  obtain ⟨hlow,hmid,hhigh⟩ := hm t ht htn
  rcases le_total U ((log n)^((1:ℝ)/3)) with h|h
  · have hw : U ≤ √(log n*log (log n)) := by
      refine h.trans ((rpow_le_rpow_of_exponent_le hl (by norm_num : (1:ℝ)/3 ≤ 1/2)).trans ?_)
      rw [← sqrt_eq_rpow]
      exact sqrt_le_sqrt (le_mul_of_one_le_right hp.le hJ)
    have hbound := hf t ht ht' hw
    have hh := (mul_le_mul_of_nonneg_left hbound (one_div_pos.mpr hc).le).trans
      (mul_le_mul_of_nonneg_right hc' hz)
    rw [← mul_assoc,one_div, inv_mul_cancel₀ hc.ne',one_mul] at hh
    exact max_le hh (((div_le_self (exp_pos d).le (by linarith : 1 ≤ 1+d)).trans
      ((exp_le_exp.mpr (hlow h)).trans hj)).trans ((le_max_left _ _).trans hh))
  rcases le_total U ((log n)^((2:ℝ)/3)) with h'|h'
  · obtain ⟨h₁,h₂⟩ := hr t ht htn h h'
    apply max_le (h₁.trans (mul_le_mul_of_nonneg_right hc'' hz))
    rcases hmid h h' with he₁|he₁
    · exact le_trans (le_mul_of_one_le_left (by positivity : 0 ≤ exp d/(1+d))
        (by norm_num : (1:ℝ) ≤ 2)) (he' he₁)
    · rw [mul_div_assoc] at he₁
      exact he₁.trans ((mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 100)).trans
        (mul_le_mul_of_nonneg_right hc'' hz))
  obtain ⟨he₁,he₂⟩ := hhigh h'
  have hu : U ≤ log n := log_le_log (div_pos (ht₀.trans_le ht₂) ht₀) (div_le_self (by positivity) ht₁)
  exact (global_large hl (zero_lt_one.trans_le hJ) (by linarith [log_le_sub_one_of_pos hp])
    ((rpow_pos_of_pos hp _).le.trans h) hu he₂).trans (he' he₁)

theorem global_lower {t : ℕ → ℕ} (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n)
    (hk : Tendsto (fun n : ℕ => (t n:ℝ)/n) atTop (nhds 0)) :
    (fun n => globalScale n (t n)) =O[atTop] (fun n => (f (π n+t n) n:ℝ)) := by
  obtain ⟨C,_,h⟩ := global_lower_uniform
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [ht,h,hk.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n hn hf hh hl hp
  change 1 ≤ log n at hl
  have hn' := (div_lt_iff₀ (Nat.cast_pos.mpr hp : (0:ℝ)<n)).mp hh
  rw [one_div, inv_mul_eq_div] at hn'
  have hpos : 0 ≤ globalScale n (t n) :=
    (log_nonneg hl).trans ((le_max_left _ _).trans (le_max_left _ _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos, abs_of_nonneg (by positivity)]
  exact hf _ hn hn'.le

end
end KiwiLean.P16a
