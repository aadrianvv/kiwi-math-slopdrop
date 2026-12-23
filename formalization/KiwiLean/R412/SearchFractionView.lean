import KiwiLean.R412.SearchFractionCharge
import Mathlib.Data.Nat.Size

/-! The binary representation of a rational input, together with a bridge
from an arbitrary canonical output of the machine. This is the data format;
using it does not license unit-cost evaluation of an unevaluated expression. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

theorem read_bits (n : ℕ) : value n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h,value,ih,Nat.bit_val]
    cases b <;> simp; omega

def bitsOf (q : ℚ) : Fraction :=
  ⟨⟨decide (q.num<0),q.num.natAbs.bits⟩,q.den.bits⟩

theorem bitsOf_read (q : ℚ) : (bitsOf q).read=q := by
  change mkRat (if decide (q.num<0) then -(value q.num.natAbs.bits:ℤ) else (value q.num.natAbs.bits:ℤ))
    (value q.den.bits)=q
  rw [read_bits,read_bits,Int.natCast_natAbs]
  by_cases h : q.num<0
  · simp [h,abs_of_neg h]
  simp [h,abs_of_nonneg (le_of_not_gt h)]

theorem bitsOf_valid (q : ℚ) : (bitsOf q).valid := by
  change 0<value q.den.bits; rw [read_bits]; exact q.den_pos

theorem bitsOf_width {q : ℚ} {w : ℕ} (h : Within w q) : (bitsOf q).width≤w := by
  change max q.num.natAbs.bits.length q.den.bits.length≤w
  rw [Nat.size_eq_bits_len,Nat.size_eq_bits_len]
  exact max_le (Nat.size_le.mpr h.1) (Nat.size_le.mpr h.2)

#print axioms bitsOf_read
#print axioms bitsOf_width
end KiwiLean.R412.BitWork
