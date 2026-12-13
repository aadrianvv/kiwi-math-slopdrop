module

public import KiwiLean.P16a.GlobalLower
public import Mathlib.NumberTheory.Chebyshev

/-! Classical upper bound at and below the start of the crossover. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Real
open scoped Nat.Prime

private lemma small_exponent {L v : ℝ} (hl : 2 ≤ L) (hv : v ≤ 1/3 + 10^8/L) :
    L/2 - 3*10^8 ≤ L*B v ∧ 1+L*B v ≤ L := by
  have hp : 0 < L := by linarith
  have h := chain_le_B (show (1:ℝ)/3 ≤ 1/3 + 10^8/L by
    exact le_add_of_nonneg_right (by positivity))
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans (antitone_B hv)) hp.le),?_⟩
  · unfold chain
    field_simp
    linarith
  · linarith only [mul_le_mul_of_nonneg_left (B_le_half v) hp.le,hl]

/-- Up to a bounded displacement past the cubic cutoff, the shifted
exponent differs from half the ambient logarithm by at most a constant. -/
theorem global_small :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t →
      log t + log (log n) - log n/3 ≤ 10^8 →
      (f (π n+t) n:ℝ) ≤ exp (10^10)*globalScale n t := by
  have hs := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hs.eventually (Chebyshev.eventually_primeCounting_le zero_lt_one),
    hl.eventually_ge_atTop 2,eventually_gt_atTop 0] with n hc hL hn t ht h
  let L := log n
  let v := min 1 ((log t+log L)/L)
  let d := L*B v
  change 2 ≤ L at hL
  have hp : 0 < L := by linarith
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hv : v ≤ 1/3 + 10^8/L := by
    refine le_trans (min_le_right _ _) ?_
    rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    change log t + log L - L/3 ≤ 10^8 at h
    linarith only [h]
  obtain ⟨hd,hden⟩ := small_exponent hL hv
  have hd₀ : 0 ≤ d := mul_nonneg hp.le (B_nonneg _)
  have he : exp (L/2) = √(n:ℝ) := by rw [exp_half,exp_log hn']
  change (π ⌊√(n:ℝ)⌋₊:ℝ) ≤ (log 4 + 1) * √(n:ℝ) / log √(n:ℝ) at hc
  rw [nat_floor_real_sqrt_eq_nat_sqrt,log_sqrt hn'.le,← he] at hc
  rw [le_div_iff₀ (by change 0 < L/2; positivity)] at hc
  have hf : (f (π n+t) n:ℝ) ≤ 2*(π n.sqrt:ℝ)+1 := by
    exact_mod_cast f_le_classical (by omega : π n < π n+t)
  have hsize : (f (π n+t) n:ℝ)*L ≤ 20 * exp (L/2) := by
    change (π n.sqrt:ℝ)*(L/2) ≤ _ at hc
    linarith only [mul_le_mul_of_nonneg_right hf hp.le,hc,add_one_le_exp (L/2),exp_pos (L/2),
      mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4))
        (exp_pos (L/2)).le]
  have hscale : exp d/(1+d) ≤ globalScale n t := le_max_right _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hscale (exp_pos _).le)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (f (π n+t) n:ℝ)*L := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg _)
    _ ≤ 20 * exp (L/2) := hsize
    _ ≤ exp 20 * exp (L/2) := mul_le_mul_of_nonneg_right
      (by linarith only [add_one_le_exp 20]) (exp_pos _).le
    _ ≤ exp (10^10) * exp d := by
      rw [← exp_add,← exp_add,exp_le_exp]
      change L/2 - 3*10^8 ≤ d at hd
      linarith only [hd]

end KiwiLean.P16a
