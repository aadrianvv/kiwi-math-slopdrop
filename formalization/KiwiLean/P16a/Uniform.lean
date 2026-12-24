module

public import KiwiLean.P16a.WindowMiddle
public import KiwiLean.P16a.WindowPadding
public import KiwiLean.P16a.UniformHigh
public import KiwiLean.P16a.UniformChain
public import KiwiLean.P16a.UniformLower

/-! A uniform logarithmic error for all admissible positive excesses.
The exponent may vary with n without any convergence assumption. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Finset Real
open scoped Nat.Prime

private lemma log_estimate {n r : ℕ} {a : ℝ} (hn : 1 < (n:ℝ))
    (hr : 0 < r) (hle : (r:ℝ) ≤ (n:ℝ)^a) : log r / log n ≤ a := by
  have hh := log_le_log (Nat.cast_pos.mpr hr) hle
  rw [log_rpow (by linarith : 0 < (n:ℝ))] at hh
  exact (div_le_iff₀ (log_pos hn)).mpr hh

theorem uniform_upper :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → π n + t < n →
      log (f (π n+t) n) / log n ≤ B (log t / log n) + 200000 * (log (log n) / log n) := by
  filter_upwards [eventually_window,uniform_padding,uniform_high_upper]
    with n H hp hh t ht hk
  let θ := log t / log n
  let j := log (log n) / log n
  let d := 40*j
  have hd : 0 < d := H.pos
  have hs : d ≤ 1/1000000 := H.small
  have hj : 0 < j := by unfold d at hd; linarith
  have hn : 1 < (n:ℝ) := by exact_mod_cast H.base
  have hk' : π n < π n + t := by omega
  have hpos := f_pos hk' hk
  change _ ≤ B θ + 200000*j
  by_cases hhi : 1/2+30*j ≤ θ
  · rw [B_eq_D (by linarith : 7/15 ≤ θ)]
    exact (hh t ht hk hhi).trans (show D θ+200*j ≤ _ by linarith)
  by_cases hlo : θ ≤ 1/3+1000*d
  · have hb : 1/2 + d ≤ B θ + 200000*j := by
      rcases le_or_gt θ (1/3) with ha|ha
      · rw [B_eq_half ha]; unfold d; linarith
      have hv := chain_le_B ha.le
      unfold chain at hv
      unfold d at hlo ⊢
      linarith
    apply le_trans _ hb
    apply log_estimate hn hpos
    have hu : (f (π n+t) n:ℝ)^2 ≤ 4*n := by exact_mod_cast f_sq_le hk'
    have hq : (f (π n+t) n:ℝ) ≤ 2 * √(n:ℝ) := by
      nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n),sqrt_nonneg (n:ℝ)]
    rw [rpow_add H.npos,← sqrt_eq_rpow,mul_comm]
    exact hq.trans (mul_le_mul_of_nonneg_right
      (le_trans (by norm_num : (2:ℝ) ≤ 16) H.large.sixteen) (sqrt_nonneg _))
  let a := min θ (1/2)
  have ha : 1/3+1000*d ≤ a := le_min (by linarith) (by linarith)
  have ha' : a ≤ 1/2 := min_le_right _ _
  have ht' : (n:ℝ)^a ≤ t := by
    refine (rpow_le_rpow_of_exponent_le H.one (show a ≤ θ from min_le_left _ _)).trans_eq ?_
    rw [rpow_def_of_pos H.npos]
    unfold θ
    rw [mul_div_cancel₀ _ (log_pos hn).ne',exp_log (by positivity)]
  have hb : 1/6 ≤ B a := B_half.symm.trans_le (antitone_B ha')
  have hf := hp (π n + t) (B a + 120*d) hk'.le (by linarith)
    (by linarith [B_le_half a]) (fun _ hA hcard => H.middle ha ha' ht' hA hcard)
  have he : B a + 120*d ≤ B θ + 200000*j := by
    rcases le_total θ (1/2) with hθ | hθ
    · rw [show a = θ from min_eq_left hθ]
      unfold d
      linarith
    rw [show a = 1/2 from min_eq_right hθ,B_half]
    have hu := term_le_D θ (by decide : 3 ≤ 3)
    rw [term_three] at hu
    have hv := D_le_B (show 1/3 ≤ θ by linarith)
    unfold d
    linarith
  apply le_trans _ he
  exact log_estimate hn hpos ((Nat.cast_le.mpr hf).trans (Nat.floor_le (by positivity)))

theorem uniform_log :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → π n + t < n →
      |log (f (π n+t) n) - log n * B (log t / log n)| ≤ 200000 * log (log n) := by
  filter_upwards [uniform_upper,uniform_pool_lower,uniform_chain_lower,
    eventually_gt_atTop 1,(tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1] with n hu hp hc hn hj t ht hk
  have hl := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have hf : 0 ≤ log (log n) := log_nonneg hj
  rw [abs_le]
  constructor
  · rcases le_total (log t / log n) (7/15) with h|h
    · have h₁ := (le_div_iff₀ hl).mp (hc t ht hk h)
      rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hl.ne'] at h₁
      linarith
    · rw [B_eq_D h]
      have h₁ := (le_div_iff₀ hl).mp (hp t ht hk h)
      rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hl.ne'] at h₁
      linarith
  · have h₁ := (div_le_iff₀ hl).mp (hu t ht hk)
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ hl.ne'] at h₁
    linarith

end KiwiLean.P16a
