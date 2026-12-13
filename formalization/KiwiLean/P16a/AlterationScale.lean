module

public import KiwiLean.P16a.CriticalPoolBudget

/-! Scale comparisons for the alteration construction at the balanced
arity. Both logarithmic costs have leading constant 1/√2. -/
@[expose] public section

namespace KiwiLean.P16a
open Real Filter Critical.Pool

private lemma balanced_arity {L : ℝ} (hL : 1 < L) :
    ⌊√(2*L/log L)⌋₊ = arity (√2) L := by
  have hp := zero_lt_one.trans hL
  have hl := log_pos hL
  have hw := w_pos hL
  unfold arity
  congr 1
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [sq_sqrt (by positivity),mul_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    div_pow,W,sq_sqrt (mul_pos hp hl).le]
  field_simp

/-- With r the integer part of √(2L/J), the pool size and the loss
in the supply of products satisfy matching upper bounds. -/
theorem alteration_scale {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let L := log n
      let J := log L
      let W := √(L*J)
      let r := ⌊√(2*L/J)⌋₊
      let μ := L / r
      2 ≤ r ∧ 512 ≤ μ ∧ 2*(r:ℝ) ≤ μ ∧ (r:ℝ)*μ = L ∧
        μ+r+1 ≤ (1/√2+ε)*W ∧ (r:ℝ)*log (64*μ) ≤ (1/√2+ε)*W := by
  have hp : 0 < √(2:ℝ) := by positivity
  have h₁ : √2/2 < 1/√2+ε := by
    rw [show √2/2 = 1/√2 by
      rw [div_eq_div_iff (by norm_num) hp.ne',← sq,sq_sqrt (by norm_num),one_mul]]
    exact lt_add_of_pos_right _ he
  have h₂ : 1/√2 < 1/√2+ε := lt_add_of_pos_right _ he
  have hrμ := ((arity_small hp).const_mul 2).eventually_lt (center_scale hp) (by linarith)
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_gt_atTop 1,ht.eventually ((arity_large hp).eventually_ge_atTop 2),
    ht.eventually ((center_large hp).eventually_ge_atTop 512),ht.eventually hrμ,
    ht.eventually ((pool_cost hp).eventually_lt_const h₁),
    ht.eventually ((supply_cost hp).eventually_lt_const h₂)] with n hL hr hm hrm hb hs
  have hw := w_pos hL
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hw] at hrm
  rw [div_lt_iff₀ hw] at hb hs
  change 1 < log n at hL
  dsimp only
  rw [balanced_arity hL]
  have hr' : 0 < arity (√2) (log n) := lt_of_lt_of_le (by decide : 0 < 2) hr
  refine ⟨hr,hm,hrm.le,mul_div_cancel₀ _ (by positivity),hb.le,?_⟩
  exact (le_add_of_nonneg_left (log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans hs.le

end KiwiLean.P16a
