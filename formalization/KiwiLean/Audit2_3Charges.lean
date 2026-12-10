module
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-! Integrality improves the fractional weight bound to the colour-class cardinality. -/
public section
namespace KiwiLean.Audit2_3

/-- Budget comparisons for an arbitrary cover and for the colour-one cover.
The common baseline cancels before rounding to an integer. -/
theorem charge_rounding {n c t base : ℕ}
    {a222 a33 a42 a6 s5 s41 s32 s221 s311 : ℕ}
    {b222 b33 b42 b6 : ℕ}
    (ha : base + 18*a222 + 16*a33 + 27*a42 + 53*a6 +
      91*s5 + 53*s41 + 64*s32 + 42*s221 + 38*s311 ≤ 144*c)
    (hb : 144*t = base + 18*b222 + 16*b33 + 27*b42 + 53*b6)
    (hv : ¬2 ∣ n → n ≤ a42+a6+s41+s5)
    (hp : ¬2 ∣ n → n.choose 2 ≤ a42+3*a222+s32+s221)
    (h3 : ¬3 ∣ n → n ≤ a6+2*a33+s311+s41+s5+s32)
    (hb6 : b6 = (if 2 ∣ n then 0 else 1)*(if 3 ∣ n then 0 else 1))
    (hb42 : b42+b6 = (if 2 ∣ n then 0 else n))
    (hb33 : 2*b33+b6 = (if 3 ∣ n then 0 else n))
    (hb222 : 3*b222+b42 = (if 2 ∣ n then 0 else n.choose 2)) :
    t ≤ c := by
  by_contra! htc
  have hgap : c+1 ≤ t := htc
  by_cases h2 : 2 ∣ n <;> by_cases hthree : 3 ∣ n <;>
    simp only [h2, hthree, ite_true, ite_false, not_true_eq_false, not_false_eq_true,
      false_implies, true_implies, zero_mul, one_mul] at hv hp h3 hb6 hb42 hb33 hb222 <;>
    linarith [Nat.zero_le a222,Nat.zero_le a33,Nat.zero_le a42,Nat.zero_le a6,
      Nat.zero_le s5,Nat.zero_le s41,Nat.zero_le s32,Nat.zero_le s221,Nat.zero_le s311,
      Nat.zero_le b222,Nat.zero_le b33,Nat.zero_le b42,Nat.zero_le b6]

end KiwiLean.Audit2_3
