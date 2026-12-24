import KiwiLean.R209.SmallOrderCounting
import KiwiLean.R209.SmallOrderNumerics
import KiwiLean.R209.TemplateTableFamily
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# R209: existence of the small-order family and resulting template table

The size is exactly r^96, and the same family supplies all the ranks for
the genuine polynomial templates. Only finite existence, not an efficient
algorithm for finding the orders, has been proved here.
-/

namespace KiwiLean.R209

variable {p r b : ℕ}

section SmallOrders

variable [Fact r.Prime]

/-- The exact r^96 small orders of §4.2, obtained by the finite counting
bound, with every two different orders satisfying the literal strict cutoff. -/
theorem exists_small_order_family (large : 2 ^ 170 ≤ r) :
    ∃ family : Fin (r ^ 96) ↪ (ZMod r ≃ Fin r),
      ∀ u v, u ≠ v → commonOrderLength (family u) (family v) < smallOrderWitnessLength r := by
  obtain ⟨within, budget⟩ := small_order_factorial_budget large
  exact exists_field_order_family_of_factorial_budget within budget

/-- The equivalent real bound used in the text: each distinct pair of
small orders has LCS less than 4 sqrt(r). -/
theorem exists_small_order_family_real (large : 2 ^ 170 ≤ r) :
    ∃ family : Fin (r ^ 96) ↪ (ZMod r ≃ Fin r),
      ∀ u v, u ≠ v → (commonOrderLength (family u) (family v) : ℝ) < 4 * Real.sqrt (r : ℝ) := by
  obtain ⟨family, cutoff⟩ := exists_small_order_family (r := r) large
  exact ⟨family, fun u v different => Nat.lt_ceil.1 (cutoff u v different)⟩

end SmallOrders

section Tables

variable [Fact p.Prime] [Fact r.Prime]

/-- No low-LCS family is assumed here: combine its finite existence with
the actual polynomial table construction of §4.3. -/
theorem exists_lowLCS_template_table (large : 2 ^ 170 ≤ r)
    (enoughLetters : p ≤ r ^ 3) (enoughSlots : 95 * r ≤ b) :
    ∃ table : Fin (p ^ 32) → SlotTemplate p b,
      ∀ a c, a ≠ c → templateScore (table a) (table c) ≤ 1540 * b * r := by
  obtain ⟨family, cutoff⟩ := exists_small_order_family (r := r) large
  exact exists_polynomial_template_table family
    (fun u v different => squared_le_sixteen_mul_of_lt_witnessLength (cutoff u v different))
    enoughLetters enoughSlots

/-- The stated (3) table score under the given prime-size comparison, without
a supplied low-LCS family. The choice of r is separate. -/
theorem exists_lowLCS_template_table_cube_root (large : 2 ^ 170 ≤ r)
    (enoughLetters : p ≤ r ^ 3) (enoughSlots : 95 * r ≤ b)
    (upperPrime : (r : ℝ) ≤ 4 * (p : ℝ) ^ (1 / 3 : ℝ)) :
    ∃ table : Fin (p ^ 32) → SlotTemplate p b,
      ∀ a c, a ≠ c → (templateScore (table a) (table c) : ℝ) ≤
        8192 * (b : ℝ) * (p : ℝ) ^ (1 / 3 : ℝ) := by
  obtain ⟨table, score⟩ := exists_lowLCS_template_table large enoughLetters enoughSlots
  refine ⟨table, fun a c different => ?_⟩
  calc
    (templateScore (table a) (table c) : ℝ) ≤ 1540 * (b : ℝ) * (r : ℝ) := by
      exact_mod_cast score a c different
    _ ≤ 1540 * (b : ℝ) * (4 * (p : ℝ) ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left upperPrime (by positivity)
    _ = 6160 * (b : ℝ) * (p : ℝ) ^ (1 / 3 : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (6160 : ℝ) ≤ 8192) (Nat.cast_nonneg b))
      (Real.rpow_nonneg (Nat.cast_nonneg p) _)

end Tables

end KiwiLean.R209
