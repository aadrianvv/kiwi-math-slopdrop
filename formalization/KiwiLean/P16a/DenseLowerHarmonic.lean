module

public import KiwiLean.P16a.PrimesGrowth

/-! A lower bound for the reciprocal-prime sum by discrete partial summation. -/
@[expose] public section
namespace KiwiLean.P16a.Dense
open Finset Filter Real
open scoped Nat.Prime
noncomputable section

def harmonic (n : ℕ) := ∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹

private lemma step (n : ℕ) (hn : 8 ≤ n) :
    harmonic (n+1) - (π (n+1):ℝ) / (n+1:ℝ) =
    harmonic n - (π n:ℝ) / n + (π n:ℝ) / ((n:ℝ)*(n+1)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    harmonic, harmonic, Nat.primesLE_succ]
  split
  · rw [sum_insert (Nat.notMem_primesLE _), card_insert_of_notMem (Nat.notMem_primesLE _)]
    push_cast
    field_simp
    ring
  · field_simp
    ring

private lemma log_step {x : ℝ} (hx : 1 < x) :
    log (log (x+1)) - log (log x) ≤ 1 / (x * log x) := by
  have hx' : 0 < x := by linarith
  have hl := log_pos hx
  have hl' := log_pos (show 1 < x+1 by linarith)
  have h := log_le_sub_one_of_pos (div_pos (show 0 < x+1 by positivity) hx')
  rw [log_div (by positivity) hx'.ne'] at h
  rw [← log_div hl'.ne' hl.ne']
  refine (log_le_sub_one_of_pos (div_pos hl' hl)).trans ?_
  field_simp
  field_simp at h
  linarith

private lemma increment {n : ℕ} (hn : 8 ≤ n) :
    log 2 / 8 * (log (log ((n:ℝ)+1)) - log (log n)) ≤
      (π n:ℝ) / ((n:ℝ)*(n+1)) := by
  have hn' : 8 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₁ : 1 < (n:ℝ) := by linarith
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hh := primeCounting_mul_log_lower hn'
  rw [Nat.floor_natCast] at hh
  have hc := log_pos (show (1:ℝ) < 2 by norm_num)
  have hl := log_pos hn₁
  refine (mul_le_mul_of_nonneg_left (log_step hn₁) (by positivity : 0 ≤ log 2 / 8)).trans ?_
  field_simp
  linarith only [hh, mul_le_mul_of_nonneg_left hn₁.le hc.le]

private lemma partial_sum (n : ℕ) (hn : 8 ≤ n) :
    log 2 / 8 * (log (log n) - log (log 8)) ≤ harmonic n - (π n:ℝ) / n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : ∑ p ∈ Nat.primesLE 8, (1:ℝ)/8 ≤ harmonic 8 := by
      refine sum_le_sum fun p hp => ?_
      rw [← one_div]
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos)
        (by exact_mod_cast Nat.le_of_mem_primesLE hp)
    rw [sum_const,nsmul_eq_mul,Nat.primesLE_card_eq_primeCounting] at h
    norm_num only [Nat.cast_ofNat]
    linarith
  | succ n hn ih =>
    rw [Nat.cast_succ, step n hn]
    linarith only [ih,increment hn]

theorem harmonic_lower : ∀ᶠ n : ℕ in atTop,
    log 2 / 16 * log (log n) ≤ harmonic n ∧ 1 ≤ harmonic n := by
  have hc := log_pos (show (1:ℝ) < 2 by norm_num)
  have hlim := tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 8, hlim.eventually_ge_atTop (2*log (log 8)),
    hlim.eventually_ge_atTop (16/log 2)] with n hn h h'
  change 2 * log (log 8) ≤ log (log n) at h
  change 16 / log 2 ≤ log (log n) at h'
  have hl : log 2 / 16 * log (log n) ≤ harmonic n := by
    linarith only [mul_le_mul_of_nonneg_left h hc.le, partial_sum n hn,
      (by positivity : 0 ≤ (π n:ℝ) / n)]
  exact ⟨hl, le_trans (by linarith only [(div_le_iff₀ hc).mp h']) hl⟩

end
end KiwiLean.P16a.Dense
