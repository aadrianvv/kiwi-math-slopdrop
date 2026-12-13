module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Summing the errors of the scans

Each level contributes its number of blocks times a per-block bound.
The initial levels with fewer than `L^4` blocks have fewer than `2 L^4`
blocks altogether. On the remaining levels a fixed logarithmic loss is
absorbed in the difference between the half and two-thirds powers.
-/

@[expose] public section

namespace KiwiLean.P5a.ScanBudget

open Finset Real Filter Asymptotics

/-- Every positive power of the density absorbs any fixed power of the
logarithm, including the factor of two inside the logarithm. -/
theorem log_pow_littleO (c : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun ρ : ℝ => log (2 * ρ) ^ c) =o[atTop] fun ρ => ρ ^ b := by
  refine isLittleO_iff.mpr fun ε hε => ?_
  obtain ⟨u, hu⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop c hb).bound (show 0 < ε / (2 : ℝ)^b by positivity))
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop u] with ρ hρ huρ
  have h := hu (2 * ρ) (by linarith)
  have h0 : 0 ≤ ρ := by linarith
  have hp : 0 < (2 : ℝ)^b := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 b),
    abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 2 * ρ) b)] at h ⊢
  rw [Real.mul_rpow (by norm_num) h0, ← mul_assoc, div_mul_cancel₀ ε hp.ne'] at h
  exact h

theorem power_log_littleO (c : ℝ) {a b : ℝ} (hab : a < b) :
    (fun ρ : ℝ => ρ ^ a * log (2 * ρ) ^ c) =o[atTop] fun ρ => ρ ^ b := by
  refine isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0,
    (log_pow_littleO c (sub_pos.mpr hab)).bound hε] with ρ hρ h
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
  rw [mul_left_comm, ← norm_mul, ← Real.rpow_add hρ, add_sub_cancel]

/-- The bound `B₀` remains negligible at any fixed logarithmic cost. -/
theorem base_littleO (c : ℝ) :
    (fun ρ : ℝ => √ρ * log (2 * ρ)^4 * log (2 * ρ)^c) =o[atTop]
      fun ρ => ρ ^ (2 / 3 : ℝ) := by
  refine (power_log_littleO (4 + c) (by norm_num : (1 / 2 : ℝ) < 2 / 3)).congr' ?_
    (EventuallyEq.rfl)
  filter_upwards [eventually_ge_atTop 1] with ρ hρ
  rw [Real.rpow_add (log_pos (by linarith : 1 < 2 * ρ)), Real.sqrt_eq_rpow, mul_assoc,
    show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.rpow_natCast]

theorem sqrt_base_littleO (c : ℝ) :
    (fun ρ : ℝ => √(√ρ * log (2 * ρ)^4) * log (2 * ρ)^c) =o[atTop]
      fun ρ => ρ ^ (1 / 3 : ℝ) := by
  refine (power_log_littleO (2 + c) (by norm_num : (1 / 4 : ℝ) < 1 / 3)).congr' ?_
    (EventuallyEq.rfl)
  filter_upwards [eventually_ge_atTop 1] with ρ hρ
  have h : √(√ρ) = ρ ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.rpow_add (log_pos (by linarith : 1 < 2 * ρ)), Real.sqrt_mul (sqrt_nonneg _), h,
    show log (2 * ρ)^4 = (log (2 * ρ)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _),
    mul_assoc, show (2 : ℝ) = ↑(2 : ℕ) by norm_num, Real.rpow_natCast]

theorem eventually_base_le :
    ∀ᶠ ρ : ℝ in atTop, √ρ * log (2 * ρ)^4 ≤ ρ ^ (2 / 3 : ℝ) := by
  filter_upwards [eventually_ge_atTop 0,
    (base_littleO 0).bound (show (0 : ℝ) < 1 by norm_num)] with ρ hρ h
  simpa only [Real.rpow_zero, mul_one, one_mul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ √ρ * log (2 * ρ)^4),
    abs_of_nonneg (by positivity : 0 ≤ ρ ^ (2 / 3 : ℝ))] using h

/-- Coarse levels contribute at most twice the cutoff in total. -/
theorem coarse_geometric {x : ℝ} (hx : 0 ≤ x) (q : ℕ) :
    (∑ j ∈ range q, if (2 : ℝ)^j < x then (2 : ℝ)^j else 0) ≤ 2 * x := by
  induction q with
  | zero => simpa using hx
  | succ q ih =>
    rw [sum_range_succ]
    split
    · have h₁ : (∑ j ∈ range q, if (2 : ℝ)^j < x then (2 : ℝ)^j else 0) ≤
          ∑ j ∈ range q, (2 : ℝ)^j := by
        refine sum_le_sum fun j _ => ?_
        split <;> first | exact le_rfl | positivity
      rw [geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) q] at h₁
      linarith
    · simpa using ih

/-- Sum the level bounds before substituting the two error estimates. -/
theorem sum_split {F G x C : ℝ} {e : ℕ → ℝ} {m : ℕ}
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hx : 0 ≤ x) (hC : 0 ≤ C)
    (hfine : ∀ j ≤ m + 1, x ≤ (2 : ℝ)^j → e j ≤ C * (2 : ℝ)^j * F)
    (hcoarse : ∀ j ≤ m + 1, (2 : ℝ)^j < x → e j ≤ C * (2 : ℝ)^j * G) :
    (∑ j ∈ range (m + 2), e j) ≤ 4 * C * (2 : ℝ)^m * F + 2 * C * x * G := by
  calc
    _ ≤ ∑ j ∈ range (m + 2),
        (C * F * (2 : ℝ)^j + C * G * (if (2 : ℝ)^j < x then (2 : ℝ)^j else 0)) := by
      refine sum_le_sum fun j hj => ?_
      have hj' : j ≤ m + 1 := Nat.le_of_lt_succ (mem_range.mp hj)
      split
      · next h =>
        refine (hcoarse j hj' h).trans ?_
        rw [mul_right_comm C _ G]
        exact le_add_of_nonneg_left (by positivity)
      · next h =>
        rw [mul_zero, add_zero, mul_right_comm C F]
        exact hfine j hj' (le_of_not_gt h)
    _ ≤ C * F * (4 * (2 : ℝ)^m) + C * G * (2 * x) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (mul_le_mul_of_nonneg_left (coarse_geometric hx _) (by positivity))
      rw [geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num), pow_add]
      linarith
    _ = _ := by ring

theorem coarse_le {L ρ : ℝ} (hL : 1 ≤ L) (hρ : L ^ (3 / 2 : ℝ) ≤ ρ) :
    √(ρ * L) + L ≤ 2 * L * ρ ^ (2 / 3 : ℝ) := by
  have hρ1 : 1 ≤ ρ := (Real.one_le_rpow hL (by norm_num)).trans hρ
  have hs : √ρ ≤ ρ ^ (2 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num)
  have ht : √L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hR : 1 ≤ ρ ^ (2 / 3 : ℝ) := Real.one_le_rpow hρ1 (by norm_num)
  rw [Real.sqrt_mul (by linarith : 0 ≤ ρ)]
  have hu := mul_le_mul hs ht (sqrt_nonneg _) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hR (by linarith : 0 ≤ L)]

theorem sum_le_of_absorbed {L ρ C : ℝ} {m : ℕ} {e : ℕ → ℝ}
    (hC : 0 ≤ C) (hL : 1 ≤ L) (hρ : L ^ (3 / 2 : ℝ) ≤ ρ) (hm : L^12 ≤ (2 : ℝ)^m)
    (hbase : √ρ * log (2 * ρ)^4 ≤ ρ ^ (2 / 3 : ℝ))
    (hfine : ∀ j ≤ m + 1, L^4 ≤ (2 : ℝ)^j →
      e j ≤ C * (2 : ℝ)^j * (√ρ * log (2 * ρ)^4))
    (hcoarse : ∀ j ≤ m + 1, (2 : ℝ)^j < L^4 →
      e j ≤ C * (2 : ℝ)^j * (√(ρ * L) + L)) :
    (∑ j ∈ range (m + 2), e j) ≤ 8 * C * (2 : ℝ)^m * ρ ^ (2 / 3 : ℝ) := by
  have hL0 : 0 ≤ L := by linarith
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
  have hpow : L^5 ≤ (2 : ℝ)^m := (pow_le_pow_right₀ hL (by decide : 5 ≤ 12)).trans hm
  refine (sum_split (by positivity) (by positivity) (by positivity) hC hfine hcoarse).trans ?_
  calc
    _ ≤ 4 * C * (2 : ℝ)^m * ρ ^ (2 / 3 : ℝ) +
        2 * C * L^4 * (2 * L * ρ ^ (2 / 3 : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hbase (by positivity))
        (mul_le_mul_of_nonneg_left (coarse_le hL hρ) (by positivity))
    _ = 4 * C * ρ ^ (2 / 3 : ℝ) * ((2 : ℝ)^m + L^5) := by ring
    _ ≤ 4 * C * ρ ^ (2 / 3 : ℝ) * ((2 : ℝ)^m + (2 : ℝ)^m) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hpow _) (by positivity)
    _ = _ := by ring

/-- Summed error estimate for both groups of errors in (10), uniformly
over every sufficiently large scale and every admissible density. -/
theorem eventually_sum_le :
    ∀ᶠ L : ℝ in atTop, ∀ {ρ C : ℝ} {m : ℕ} {e : ℕ → ℝ},
      0 ≤ C → L ^ (3 / 2 : ℝ) ≤ ρ → L^12 ≤ (2 : ℝ)^m →
      (∀ j ≤ m + 1, L^4 ≤ (2 : ℝ)^j →
        e j ≤ C * (2 : ℝ)^j * (√ρ * log (2 * ρ)^4)) →
      (∀ j ≤ m + 1, (2 : ℝ)^j < L^4 →
        e j ≤ C * (2 : ℝ)^j * (√(ρ * L) + L)) →
      (∑ j ∈ range (m + 2), e j) ≤ 8 * C * (2 : ℝ)^m * ρ ^ (2 / 3 : ℝ) := by
  obtain ⟨u, hu⟩ := eventually_atTop.mp eventually_base_le
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop
    (by norm_num : (0 : ℝ) < 3 / 2)).eventually (eventually_ge_atTop u)] with L hL huL
  intro ρ C m e hC hρ hm
  exact sum_le_of_absorbed hC hL hρ hm (hu ρ (le_trans huL hρ))

end KiwiLean.P5a.ScanBudget
