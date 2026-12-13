module

public import KiwiLean.P16a.ChainGrowth
public import KiwiLean.P16a.PoolGrowth
public import KiwiLean.P16a.SupportUpper

/-!
The polynomial lower bound for every scale of excess. Below the cube-root
threshold, monotonicity transfers the chain construction from a slightly
larger excess. The classical square-root upper bound then matches it.
-/

@[expose] public section
namespace KiwiLean.P16a
open Filter Real
open scoped Nat.Prime

variable {θ b : ℝ} {t : ℕ → ℕ}

/-- The uniform pool and chain constructions together give every positive
exponent strictly below B, also for excesses with varying subpower factors. -/
theorem exponent_lower (ht : Growth t θ) (hb : 0 < b) (hb' : b < B θ) :
    ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) ^ b⌋₊ < f (π n + t n) n := by
  rcases le_or_gt θ (1 / 3) with ha | ha
  · rw [B_eq_half ha] at hb'
    obtain ⟨x, hx, hx'⟩ := exists_between
      (lt_min (by norm_num : (1 : ℝ) / 3 < 1 / 2)
        (show (1 : ℝ) / 3 < (5 - 4 * b) / 9 by linarith))
    obtain ⟨hz, hchain⟩ := lt_min_iff.mp hx'
    have hX := Growth.floor (show 0 < x by linarith)
    have hlow := eventually_chain_lower hX hx hz hb (by unfold chain; linarith)
    filter_upwards [ht.pos, ht.lt hX (ha.trans_lt hx), hlow] with n hn hlt h
    exact h.trans_le (f_antitone (Nat.lt_add_of_pos_right hn) (Nat.add_le_add_left hlt.le _))
  rcases le_or_gt θ (7 / 15) with hx | hx
  · rw [B_eq_chain ha.le hx] at hb'
    exact eventually_chain_lower ht ha (by linarith) hb hb'
  · rw [B_eq_D hx.le] at hb'
    have hθ : θ < 1 := by
      by_contra! h
      rw [D_eq_zero h] at hb'
      exact hb.not_ge hb'.le
    exact eventually_pool_lower ht ha hθ hb hb'

/-- Polynomial comparisons above and below an exponent determine the
logarithmic growth rate. At exponent zero the lower comparison is vacuous. -/
theorem Growth.of_power_bounds {g : ℕ → ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ᶠ n : ℕ in atTop, 0 < g n)
    (hl : ∀ x : ℝ, 0 < x → x < a → ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) ^ x⌋₊ < g n)
    (hu : ∀ x : ℝ, a < x → ∀ᶠ n : ℕ in atTop, g n ≤ ⌊(n : ℝ) ^ x⌋₊) :
    Growth g a := by
  refine ⟨hp, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro c hc
    rcases lt_or_ge c 0 with hneg | hnn
    · exact Eventually.of_forall fun n ↦ hneg.trans_le
        (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _))
    obtain ⟨d, hcd, hd⟩ := exists_between hc
    have hd₀ := hnn.trans_lt hcd
    have hg := Growth.floor hd₀
    filter_upwards [hg.rate.eventually_const_lt hcd, hg.pos, hl d hd₀ hd] with n h hn hle
    exact h.trans_le (div_le_div_of_nonneg_right
      (log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hle.le)) (log_natCast_nonneg _))
  · intro c hc
    obtain ⟨d, hd, hdc⟩ := exists_between hc
    have hg := Growth.floor (ha.trans_lt hd)
    filter_upwards [hg.rate.eventually_lt_const hdc, hp, hu d hd] with n h hn hle
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hle)) (log_natCast_nonneg _)) h

/-- On and below the cube-root scale the classical upper bound gives the
full exponent without any extra restriction on the excess sequence. -/
theorem small_excess (ht : Growth t θ) (ha : θ ≤ 1 / 3) :
    Growth (fun n ↦ f (π n + t n) n) (B θ) := by
  have hp := exponent_lower ht (by norm_num : (0 : ℝ) < 1 / 4)
    (by rw [B_eq_half ha]; norm_num)
  refine Growth.of_power_bounds (B_nonneg θ)
    (hp.mono fun _ h ↦ (Nat.zero_le _).trans_lt h) (fun _ ↦ exponent_lower ht) ?_
  intro c hc
  rw [B_eq_half ha] at hc
  have h := ((Growth.const (by decide : 0 < 4)).mul Growth.id).lt
    ((Growth.floor (show 0 < c by linarith)).pow 2) (by norm_num; linarith)
  filter_upwards [ht.pos, h] with n hn hu
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((f_sq_le (Nat.lt_add_of_pos_right hn)).trans hu.le)

/-- To obtain the full rate in every regime it remains to give eventual
upper bounds for all exponents above B. The strict size condition ensures
positivity even in the endpoint case B = 0. -/
theorem growth_of_upper (ht : Growth t θ) (hk : ∀ᶠ n : ℕ in atTop, π n + t n < n)
    (hu : ∀ b : ℝ, B θ < b → ∀ᶠ n : ℕ in atTop, f (π n + t n) n ≤ ⌊(n : ℝ) ^ b⌋₊) :
    Growth (fun n ↦ f (π n + t n) n) (B θ) := by
  refine Growth.of_power_bounds (B_nonneg θ) ?_ (fun _ ↦ exponent_lower ht) hu
  filter_upwards [ht.pos, hk] with n hn h
  exact f_pos (Nat.lt_add_of_pos_right hn) h

end KiwiLean.P16a
