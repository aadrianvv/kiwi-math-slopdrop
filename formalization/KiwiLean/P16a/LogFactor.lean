module

public import KiwiLean.P16a.GlobalUpper

@[expose] public section
namespace KiwiLean.P16a
open Filter Real
open scoped Nat.Prime

/-- The multiplicative error in terms of the answer itself. -/
theorem within_log_f :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (n:ℝ)/2 →
      globalScale n t ≤ C * f (π n+t) n ∧
      (f (π n+t) n:ℝ) ≤ C * globalScale n t * log (f (π n+t) n) := by
  obtain ⟨a,ha,hl⟩ := global_lower_uniform
  obtain ⟨b,hb,hu⟩ := global_upper_uniform
  refine ⟨a+2*b,by positivity,?_⟩
  have hJ := tendsto_log_atTop.comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hl,hu,hJ.eventually_ge_atTop (a*(a+1))] with n h₀ h₁ hj t ht ht'
  have h := h₀ t ht ht'
  have hp : 0 < globalScale n t :=
    (show 0 < a*(a+1) by positivity).trans_le
      (hj.trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hx : a+1 ≤ (f (π n+t) n:ℝ) :=
    le_of_mul_le_mul_left (hj.trans (((le_max_left _ _).trans (le_max_left _ _)).trans h)) ha
  have hy : (0:ℝ) < f (π n+t) n := by linarith
  have hz : 0 ≤ log (f (π n+t) n) := log_nonneg (by linarith)
  have hlog : globalLoss n t ≤ 2*log (f (π n+t) n) := by
    refine (min_le_left _ _).trans ((log_le_log hp h).trans ?_)
    rw [log_mul ha.ne' hy.ne']
    linarith only [log_le_log ha (by linarith : a ≤ (f (π n+t) n:ℝ))]
  refine ⟨h.trans (mul_le_mul_of_nonneg_right (by linarith) hy.le),?_⟩
  refine (h₁ t ht ht').trans ((mul_le_mul_of_nonneg_left hlog (mul_pos hb hp).le).trans ?_)
  linarith only [mul_nonneg (mul_pos ha hp).le hz]

end KiwiLean.P16a
