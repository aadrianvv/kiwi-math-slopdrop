import KiwiLean.R199.LevelSigns
import KiwiLean.R199.SignDiscrepancy

/-!
# Bounded reciprocal mass at either real endpoint
-/

namespace KiwiLean.R199

open Finset Filter Real
noncomputable section

private theorem sign_population {N : ℕ} (big : 0 < N) {h : Sign} (mean : 65/100 ≤ |h.mean N|)
    {t : ℝ} (pos : 0 ≤ t) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ DenseAt h.asPhase N c t (18/100) := by
  have nn := Nat.cast_nonneg (α := ℝ) N
  rcases le_abs.mp mean with hi|lo
  · have size := mul_le_mul_of_nonneg_right hi nn
    rw [h.mean_mul_neg big] at size
    refine ⟨-1, by simp, ?_⟩
    have sub : bad h.asPhase N (-1) t ⊆ h.negative N := by
      intro n hn
      obtain ⟨mem, off⟩ := mem_filter.mp hn
      rw [Nat.floor_natCast] at mem
      refine mem_filter.mpr ⟨mem, (h.unit n).resolve_left ?_⟩
      intro he
      simp only [Sign.asPhase, he, Complex.ofReal_one, mul_one, add_neg_cancel, norm_zero] at off
      exact pos.not_gt off
    unfold DenseAt
    exact (Nat.cast_le.mpr (card_le_card sub)).trans (by linarith)
  · have size := mul_le_mul_of_nonneg_right lo nn
    rw [neg_mul, h.mean_mul_pos big] at size
    refine ⟨1, norm_one, ?_⟩
    have sub : bad h.asPhase N 1 t ⊆ h.positive N := by
      intro n hn
      obtain ⟨mem, off⟩ := mem_filter.mp hn
      rw [Nat.floor_natCast] at mem
      refine mem_filter.mpr ⟨mem, (h.unit n).resolve_right ?_⟩
      intro he
      simp only [Sign.asPhase, he, Complex.ofReal_neg, Complex.ofReal_one, one_mul,
        add_neg_cancel, norm_zero] at off
      exact pos.not_gt off
    unfold DenseAt
    exact (Nat.cast_le.mpr (card_le_card sub)).trans (by linarith)

theorem sign_mass :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ h : Sign,
      65/100 ≤ |h.mean N| → mass (h.negPrimes N) ≤ C := by
  obtain ⟨C, one, all⟩ := active_mass_at
  have grow : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C, one, ?_⟩
  filter_upwards [all, grow.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with N bound big pos h mean
  obtain ⟨c, unit, dense⟩ := sign_population pos mean
    (show 0 ≤ 1/(log N)^6 by positivity)
  apply le_trans _ (bound h.asPhase c unit dense)
  apply mass_mono
  intro p hp
  obtain ⟨mem, neg⟩ := h.mem_negPrimes.mp hp
  refine mem_filter.mpr ⟨mem, ?_⟩
  have he : ‖h.asPhase.value p - 1‖ = 2 := by
    change ‖(h.value p:ℂ) - 1‖ = _
    rw [neg, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    norm_num
  have ge : 1 ≤ (log N)^4 := one_le_pow₀ big
  rw [he]
  exact ((div_le_one (zero_lt_one.trans_le ge)).mpr ge).trans_lt (by norm_num)

end
end KiwiLean.R199
