import KiwiLean.R412.SearchFractionCompareCost

/-! Common bit bill for reducing a wire numerator/denominator and for
inverting a reduced rational. The implementation uses binary gcd on
possibly non-reduced and non-minimal input words. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
def invBill (w : ℕ) := 500*(w+2)^3+3

theorem inv_limits (x : Fraction) {w : ℕ} (H : x.width≤w) :
    (invQ x).1.width≤w+1 ∧ (invQ x).2≤ invBill w := by
  let z : Fraction:=⟨⟨x.top.minus,x.bottom⟩,x.top.word⟩
  have E : z.width=x.width := max_comm ..
  exact ⟨(pack_window z).trans (Nat.add_le_add_right (E.le.trans H) 1),
    (pack_work z).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _)) 3)⟩

theorem pack_charge (z : Fraction) (w : ℕ) (H : z.width≤w) : (pack z).2≤ invBill w :=
  (pack_work z).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right H 2) _)) 3)

#print axioms pack_charge
#print axioms inv_limits
end KiwiLean.R412.BitWork
