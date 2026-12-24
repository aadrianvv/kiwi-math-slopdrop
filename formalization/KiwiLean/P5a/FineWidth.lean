module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choice of the fine-bin subdivision

Rounding a multiple of the square root of the occupation scale upwards
preserves both the hit budget and the requested growth rate.
-/

@[expose] public section
namespace KiwiLean.P5a.FineBins
open Real

theorem exists_width {A C p : ℝ} (ha : 0 ≤ A) (hc : 0 < C) (hp : 0 ≤ p) (j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∃ M : ℕ, 0 < M ∧
      (8*(1+128*((2:ℝ)^(N+j))*M) ≤ K * (2:ℝ)^N * (N:ℝ)^p) ∧
      (2*A*(C*(2:ℝ)^N*(N:ℝ)^(2*p))/M ≤ 128*((2:ℝ)^(N+j)*M)/(2*(exp 1 - 1))) := by
  have he : 0 < exp 1 - 1 := by linarith [add_one_le_exp 1]
  let D := 1 + 4*A*C*(exp 1 - 1)
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hd := zero_lt_one.trans_le hD
  refine ⟨8 * (1 + 128 * (2:ℝ)^j * (D+1)), by positivity, ?_⟩
  intro N hN
  let L := (N : ℝ)^p
  have hl : 1 ≤ L := one_le_rpow (by exact_mod_cast hN) hp
  have hl' := zero_lt_one.trans_le hl
  let M := ⌈D*L⌉₊
  have hM : D*L ≤ (M : ℝ) := Nat.le_ceil _
  have hm : 0 < (M : ℝ) := (mul_pos hd hl').trans_le hM
  refine ⟨M, by exact_mod_cast hm, ?_, ?_⟩
  · have hu : (M : ℝ) ≤ (D+1)*L :=
      (Nat.ceil_lt_add_one (mul_pos hd hl').le).le.trans (by linarith only [hl])
    have hone : 1 ≤ (2:ℝ)^N * L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hl
    rw [pow_add]
    change _ ≤ _ * _ * L
    linarith only [hone, mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (2:ℝ)^N * 2^j)]
  · have hs : 4*A*C*(exp 1 - 1) ≤ D^2 := by
      refine le_trans (b := D) (le_add_of_nonneg_left zero_le_one) ?_
      exact le_self_pow₀ hD (by decide : 2 ≠ 0)
    have hpow : (N:ℝ)^(2*p) = L^2 := by
      rw [mul_comm (2 : ℝ), show (2 : ℝ) = ↑(2 : ℕ) by norm_num,
        rpow_mul_natCast (by positivity)]
    rw [hpow, div_le_div_iff₀ hm (by positivity)]
    calc
      _ = (4*A*C*(exp 1 - 1))*L^2 * (2:ℝ)^N := by ring
      _ ≤ D^2 * L^2 * (2:ℝ)^N := by gcongr
      _ = (D*L)^2 * (2:ℝ)^N := by rw [mul_pow]
      _ ≤ (M:ℝ)^2 * (2:ℝ)^(N+j) := mul_le_mul
        (pow_le_pow_left₀ (mul_pos hd hl').le hM 2)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)) (by positivity) (sq_nonneg _)
      _ ≤ 128 * ((2:ℝ)^(N+j) * M) * M := by
        linarith only [show (0:ℝ) ≤ (M:ℝ)^2 * (2:ℝ)^(N+j) by positivity]

end KiwiLean.P5a.FineBins
