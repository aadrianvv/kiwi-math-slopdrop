module

public import KiwiLean.P5a.PolicyCodeSigned

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combining costs at a dense scale

The width budget controls the deterministic rounding error. The length budget
allows for the description of a policy, its scan and the common tail parameter.
-/

@[expose] public section
namespace KiwiLean.P5a.DenseScan

open Real

variable {N q w : ℕ} {n ρ s H C : ℝ}

private theorem half_le_log (hρ : 1 ≤ ρ) : 1/2 ≤ log (2*ρ) := by
  refine le_trans ?_ (log_le_log (by positivity : (0:ℝ) < 2) (by linarith : 2 ≤ 2*ρ))
  have h := log_le_sub_one_of_pos (by positivity : 0 < (2:ℝ)⁻¹)
  rw [log_inv] at h
  linarith

theorem pair_length {α : Type*} (f : α → List Bool) (i : α) (l : List Bool)
    (hN : 1 ≤ N) (hq : 1 ≤ q) (hρ : 1 ≤ ρ) (hC : 1 ≤ C) (hn : n ≤ N)
    (hf : ((f i).length : ℝ) ≤ C*N*q*log (2*ρ))
    (hl : (l.length : ℝ) ≤ 40 * N * q * log (2*ρ)) :
    ((PolicyCode.pair (f i, l)).length : ℝ) + n ≤ (100*C)*N*q*log (2*ρ) := by
  have hp := PolicyCode.pair_length (f i, l)
  dsimp only at hp
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hv : (N : ℝ) ≤ C*N*q :=
    (le_mul_of_one_le_left (Nat.cast_nonneg N) hC).trans
      (le_mul_of_one_le_right (by positivity) hq')
  have hlog := half_le_log hρ
  have hlog' : 0 ≤ log (2*ρ) := by linarith
  have ha := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ C*N*q)
  have hb := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (N:ℝ)*q*log (2*ρ))
  linarith only [hN', hv, ha, hb, hp, hf, hl, hn]

theorem deterministic_error (hρ : 1 ≤ ρ) (hH : H = N*(w:ℝ)) (hC : 1 ≤ C)
    (hs : (q:ℝ)*s ≤ C*w) :
    ((N*q:ℕ):ℝ)*(2*(w:ℝ)+8*q*s) ≤
      20*C*H*(√(q*ρ*log (2*ρ)) + q*log (2*ρ)) := by
  rw [hH, Nat.cast_mul]
  have hw := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) w)
  calc
    _ ≤ (N:ℝ)*q*(10*C*w) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = 20*C*(N*(w:ℝ))*(q*(1/2:ℝ)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_left (half_le_log hρ) (Nat.cast_nonneg q)).trans
        (le_add_of_nonneg_left (sqrt_nonneg _))

end KiwiLean.P5a.DenseScan
