module

public import KiwiLean.P16a.GlobalChain
public import KiwiLean.P16a.GlobalPool
public import KiwiLean.P16a.GlobalParameters

/-! A uniform lower bound for the exponential term of the global estimate. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Real
open scoped Nat.Prime

private lemma chain_exponent {L T : ℝ} (hl : 0 < L) (ht : T/L ≤ 7/15) :
    L * B (T/L) = (5*L-9*max (L/3) T)/4 := by
  rcases le_total (T/L) (1/3) with h | h
  · rw [B_eq_half h,max_eq_left (show T ≤ L/3 by linarith only [(div_le_iff₀ hl).mp h])]
    ring
  · rw [B_eq_chain h ht,max_eq_right (show L/3 ≤ T by linarith only [(le_div_iff₀ hl).mp h])]
    field_simp

private lemma exponential_of_log {d : ℝ} {a : ℕ} (hd : 2500 ≤ d)
    (h : d-log d-1100 ≤ log a) : exp d/(1+d) ≤ exp 1100 * (a:ℝ) := by
  have hd' : 0 < d := by linarith
  have hl : log d ≤ d/2 := by
    have hh := log_le_sub_one_of_pos (by positivity : 0 < d/2)
    rw [log_div hd'.ne' (by norm_num)] at hh
    linarith only [hh,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have ha : 0 < (a:ℝ) := by
    by_contra! h'
    rw [le_antisymm h' (Nat.cast_nonneg _),log_zero] at h
    linarith
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) ha.ne',log_exp,log_exp]
  linarith only [h,log_le_log hd' (by linarith : d ≤ 1+d)]

/-- At the flat and chain exponents, the loss from the chain construction
is absorbed by the size of the exponent itself. Above the crossing, the
restricted pool gives the same loss uniformly in the chosen arity. -/
theorem global_exponential :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t →
      let L := log n
      let J := log L
      let v := min 1 ((log t+J)/L)
      let d := L*B v
      J/2 ≤ d → exp d/(1+d) ≤ exp 1100 * (f (π n+t) n:ℝ) := by
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [global_chain_lower,eventually_gt_atTop 1,
    (tendsto_log_atTop.comp hL).eventually_ge_atTop 5000] with n hchain hn hj
  intro t ht L J v d hd
  change 5000 ≤ J at hj
  have hl : 0 < L := log_pos (by exact_mod_cast hn)
  have hd' : 2500 ≤ d := by linarith
  have hd₀ : 0 < d := by linarith
  have hv : (log t+J)/L < 1 := by
    by_contra! h
    have : d = 0 := by unfold d v; rw [min_eq_left h, B_one, mul_zero]
    linarith
  have he : d = L*B ((log t+J)/L) := by unfold d v; rw [min_eq_right hv.le]
  apply exponential_of_log hd'
  rcases le_total ((log t+J)/L) (7/15) with h | h
  · have hT : max (L/3) (log t+J) ≤ 7*L/15 :=
      max_le (by linarith) (by linarith only [(div_le_iff₀ hl).mp h])
    have hdL : d = (5*L-9*max (L/3) (log t+J))/4 := he.trans (chain_exponent hl h)
    have hlog := log_le_log hl (show L ≤ 5*d by linarith only [hT,hdL])
    rw [log_mul (by norm_num) hd₀.ne'] at hlog
    change J ≤ log 5 + log d at hlog
    have hf : (5*L-9*max (L/3) (log t+J))/4 - J - 1000 ≤ log (f (π n+t) n) :=
      hchain t ht hT
    linarith only [hdL,hf,hlog,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
  · have hj' : 1000 ≤ J := by linarith
    obtain ⟨r, hr, hm, hu, hlo, hhi, ht', hx, hp, hp'⟩ :=
      global_parameters_large hn ht h hv hj' (hd.trans_eq he)
    rw [he]
    exact le_trans (by linarith only)
      (global_pool_lower hn ht rfl rfl hj' (hd.trans_eq he) hr hm hu hlo hhi ht' hx hp hp')

end KiwiLean.P16a
