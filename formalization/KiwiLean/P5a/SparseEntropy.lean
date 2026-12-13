module

public import KiwiLean.P5a.SparseScanCode
public import KiwiLean.P5a.SparseCost
public import KiwiLean.P5a.SparseLeaves

/-! # Exact first-moment input for each residual stream

At resolution ratio q = R/r ≥ 1 and with k of N labels selected, the
stream has M skip counts and M signed errors. A first-moment bound
M(7+q) + CNq gives a bit count proportional to
k (1 + log(N/k))² (1 + log q), with no extra log-density factor. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real Finset SparseGrid

variable {m : ℕ} {S : Finset (ClockNode m)} {C q : ℝ}

theorem leaf_count (hS : S.Nonempty) (r : ℤ) (d : ℕ) :
    S.card ≤ (enumerate S r d).length ∧
    ((enumerate S r d).length : ℝ) ≤ 12 * S.card * (1 + log ((2:ℝ)^m / S.card)) := by
  refine ⟨enumerate_lower S r d, (Nat.cast_le.mpr (enumerate_upper S r d)).trans ?_⟩
  exact sum_node_bound (card_pos.mpr hS) ((card_le_univ S).trans_eq (card_clockNode m))
    (fun j => (nodes S j).card) (fun j _ => card_nodes hS j)

noncomputable def streamConstant (C : ℝ) := 120 * (1 + log (9+C))

theorem streamConstant_nonneg (hC : 0 ≤ C) : 0 ≤ streamConstant C :=
  mul_nonneg (by norm_num) (add_nonneg zero_le_one (log_nonneg (by linarith)))

private theorem average_bound {M N k : ℝ} (hC : 0 ≤ C) (hq : 1 ≤ q)
    (hk : 0 < k) (hm : k ≤ M) (hn : k ≤ N) :
    M * (7+q) + C * N * q ≤ M * ((8+C) * (N/k) * q) := by
  have hp := hk.trans_le hm
  have hq' := zero_le_one.trans hq
  have hh : N ≤ M * (N/k) := by
    conv_lhs => rw [← mul_div_cancel₀ N hk.ne']
    exact mul_le_mul_of_nonneg_right hm (div_nonneg (hk.le.trans hn) hk.le)
  have he : M ≤ M * (N/k) := le_mul_of_one_le_right hp.le ((one_le_div hk).mpr hn)
  linarith only [mul_le_mul_of_nonneg_left hq hp.le, mul_le_mul_of_nonneg_right he hq',
    mul_le_mul_of_nonneg_right hh (mul_nonneg hC hq')]

private theorem residual_log {p : ℝ} (hC : 0 ≤ C) (hq : 1 ≤ q) (hp : 1 ≤ p) :
    1 + log (1 + (8+C) * p * q / 2) ≤ (1+log (9+C)) * (1+log p) * (1+log q) := by
  have hl := log_nonneg (by linarith : 1 ≤ 9+C)
  have hlp := log_nonneg hp
  have hlq := log_nonneg hq
  have h₁ := one_le_mul_of_one_le_of_one_le hp hq
  have hh := log_le_log (by positivity) (show 1 + (8+C) * p * q / 2 ≤ (9+C) * p * q by
    linarith only [h₁, mul_nonneg hC (zero_le_one.trans h₁)])
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at hh
  linarith only [hh, mul_nonneg hl hlp, mul_nonneg hl hlq, mul_nonneg hlp hlq,
    mul_nonneg (mul_nonneg hl hlp) hlq]

/-- Insert the first moment directly in the signed residual code. -/
theorem residual_bits {l : List (ℕ × ℕ)} {f : ℕ → ℤ} {N k : ℝ}
    (hC : 0 ≤ C) (hq : 1 ≤ q) (hk : 0 < k) (hn : k ≤ N)
    (hlo : k ≤ l.length) (hhi : (l.length : ℝ) ≤ 12 * k * (1 + log (N/k)))
    (hs : (∑ i ∈ range l.length, SparseScan.residual f l i) ≤
      l.length * (7+q) + C * N * q) :
    ((SparseScan.code f l).length : ℝ) ≤
      streamConstant C * k * (1 + log (N/k))^2 * (1 + log q) := by
  have hp := (one_le_div hk).mpr hn
  have ha := log_nonneg hp
  have hb := log_nonneg hq
  have hc := log_nonneg (by linarith : 1 ≤ 9+C)
  have hcode := SparseScan.code_length_of_sum (by positivity : 0 ≤ (8+C) * (N/k) * q)
    (hs.trans (average_bound hC hq hk hlo hn))
  refine hcode.trans ((mul_le_mul_of_nonneg_left (residual_log hC hq hp)
    (by positivity : 0 ≤ 10 * (l.length:ℝ))).trans ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi
    (by norm_num : (0:ℝ) ≤ 10)) (by positivity)).trans_eq ?_
  unfold streamConstant
  ring

end KiwiLean.P5a.SparseReplay
