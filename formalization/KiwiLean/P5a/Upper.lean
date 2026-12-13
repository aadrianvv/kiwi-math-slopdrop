module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Summing the corrected occupation inequalities

The deterministic last step of `supporting/sharpwalk/upper.md`. We apply Young's
inequality before summing (14), retaining a small multiple of the geometric
loss history in the potential. This charges early levels only once. -/

@[expose] public section

namespace KiwiLean.P5a
open Finset Real

/-- Geometrically weighted loss through level `m`. The index in the sum is
the parent level, so that the root contributes no loss. -/
noncomputable def lossHistory (E : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range m, √(1 / 2) ^ (m - 1 - j) * E (j + 1)

/-- The factor A_m in the coding and comparison bounds (8)–(14). -/
noncomputable def codingFactor (K : ℝ) (E : ℕ → ℝ) (m : ℕ) : ℝ :=
  1 + lossHistory E (m + 1) / K

theorem lossHistory_succ (E : ℕ → ℝ) (m : ℕ) :
    lossHistory E (m + 1) = √(1 / 2) * lossHistory E m + E (m + 1) := by
  unfold lossHistory
  rw [sum_range_succ, mul_sum]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have h := mem_range.mp hj
    rw [show m + 1 - 1 - j = (m - 1 - j) + 1 by omega, pow_succ', mul_assoc]
  · simp

theorem lossHistory_nonneg {E : ℕ → ℝ} {m : ℕ}
    (hE : ∀ i < m, 0 ≤ E (i + 1)) : 0 ≤ lossHistory E m :=
  sum_nonneg fun j hj => mul_nonneg (by positivity) (hE j (mem_range.mp hj))

private theorem decay_le : √(1 / 2) ≤ 3 / 4 :=
  sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

/-- Uniform control of the early levels, independently of their number. -/
theorem lossHistory_le {E : ℕ → ℝ} {m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hE : ∀ i < m, E (i + 1) ≤ 4 * ρ) : lossHistory E m ≤ 16 * ρ := by
  induction m with
  | zero => simpa [lossHistory] using (show 0 ≤ 16 * ρ by positivity)
  | succ m ih =>
    rw [lossHistory_succ]
    have h₁ := ih (fun i hi => hE i (by omega))
    have h₂ := mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg (1 / 2))
    have h₃ := mul_le_mul_of_nonneg_right decay_le hρ
    linarith only [hE m (by omega), h₂, h₃]

private theorem comparison_young {K W : ℝ} (C : ℝ) (hK : 0 < K) (hW : 0 ≤ W) :
    C * K * √(1 + W / K) ≤ (128 * C ^ 2 + 1) * K + W / 512 := by
  have h := mul_nonneg hK.le (sq_nonneg (√(1 + W / K) - 256 * C))
  rw [sub_sq, sq_sqrt (by positivity)] at h
  have hk : K * (W / K) = W := by field_simp
  linarith only [h, hk, hK]

/-- Absorb the history term locally while keeping a quarter of each new loss. -/
theorem corrected_increment {K C : ℝ} {U E : ℕ → ℝ} {m : ℕ}
    (hK : 0 < K) (hE : ∀ i < m + 1, 0 ≤ E (i + 1))
    (hstep : U (m + 1) - U m + E (m + 1) / 2 ≤ C * K * √(codingFactor K E m)) :
    (U (m + 1) + lossHistory E (m + 1) / 128) - (U m + lossHistory E m / 128) +
      E (m + 1) / 4 ≤ (128 * C ^ 2 + 1) * K := by
  have h := hstep.trans (comparison_young C hK (lossHistory_nonneg hE))
  have h₀ : 0 ≤ lossHistory E m := lossHistory_nonneg fun i hi => hE i (by omega)
  have h₁ := mul_le_mul_of_nonneg_right decay_le h₀
  rw [lossHistory_succ] at h ⊢
  linarith only [h, h₀, h₁, hE m (by omega)]

/-- Sum (14) from the first fine parent level `s` to the terminal level `t`.
The early losses may be as large as a constant times ρ at *every* level. -/
theorem corrected_sum {K C ρ : ℝ} {U E : ℕ → ℝ} {s t : ℕ}
    (hK : 0 < K) (hρ : 0 ≤ ρ) (hst : s ≤ t)
    (hE : ∀ i < t, 0 ≤ E (i + 1)) (hearly : ∀ i < s, E (i + 1) ≤ 4 * ρ)
    (hstep : ∀ m ∈ Ico s t,
      U (m + 1) - U m + E (m + 1) / 2 ≤ C * K * √(codingFactor K E m)) :
    U t - U s + (∑ i ∈ Ico s t, E (i + 1)) / 4 ≤
      (t - s : ℕ) * ((128 * C ^ 2 + 1) * K) + ρ / 8 := by
  have h := sum_le_sum (s := Ico s t) fun i hi =>
    corrected_increment hK (fun j hj => hE j (by have := mem_Ico.mp hi; omega)) (hstep i hi)
  rw [sum_add_distrib, sum_Ico_sub (fun i => U i + lossHistory E i / 128) hst,
    sum_const, nsmul_eq_mul, Nat.card_Ico] at h
  simp_rw [div_eq_mul_inv, ← sum_mul] at h
  linarith only [h, lossHistory_nonneg hE, lossHistory_le hρ hearly]

/-- Invert the scale K₀ = ρ^(1/3) to produce the logarithmic exponent 3/2. -/
theorem upper_scale {ρ B L : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (h : ρ ≤ B * L * ρ ^ (1 / 3 : ℝ)) :
    ρ ≤ B ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ) := by
  have ha : ρ ^ (2 / 3 : ℝ) ≤ B * L := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hρ (1 / 3))
    rw [← Real.rpow_add hρ, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
    exact h
  have hb := rpow_le_rpow (by positivity) ha (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  rwa [← rpow_mul hρ.le, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one,
    Real.mul_rpow hB hL] at hb

/-- Pathwise conclusion of the sharp comparison argument. The coarse and
terminal errors need only be bounded by ρ/8 each. The constant is uniform
in the horizon, the number of coarse levels, the losses and the schedule. -/
theorem upper_of_comparisons {C D ρ L : ℝ} {U E : ℕ → ℝ} {s t : ℕ}
    (hρ : 0 < ρ) (hD : 0 ≤ D) (hL : 0 ≤ L) (hst : s ≤ t)
    (hlevels : ((t - s : ℕ) : ℝ) ≤ D * L)
    (hE : ∀ i < t, 0 ≤ E (i + 1)) (hearly : ∀ i < s, E (i + 1) ≤ 4 * ρ)
    (hstart : U s ≤ ρ / 8) (hend : 3 * ρ / 8 ≤ U t)
    (hstep : ∀ m ∈ Ico s t, U (m + 1) - U m + E (m + 1) / 2 ≤
      C * ρ ^ (1 / 3 : ℝ) * √(codingFactor (ρ ^ (1 / 3 : ℝ)) E m)) :
    ρ ≤ (8 * (128 * C ^ 2 + 1) * D) ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ) := by
  have h := corrected_sum (by positivity) hρ.le hst hE hearly hstep
  have he : 0 ≤ ∑ i ∈ Ico s t, E (i + 1) := sum_nonneg fun i hi => hE i (mem_Ico.mp hi).2
  have hl := mul_le_mul_of_nonneg_right hlevels
    (show 0 ≤ (128 * C ^ 2 + 1) * ρ ^ (1 / 3 : ℝ) by positivity)
  apply upper_scale hρ (by positivity) hL
  linarith only [h, he, hl, hstart, hend]

end KiwiLean.P5a
