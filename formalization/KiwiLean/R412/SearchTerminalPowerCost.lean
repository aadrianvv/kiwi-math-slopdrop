import KiwiLean.R412.SearchTerminalLimits

/-! The only variable exponent in the terminal gate is the actual
dyadic radius. Although its value is exponential in l, its encoded
word and every multiplication have linear width and polynomial work. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Adaptive
theorem qPowTwo_width (l : ℕ) : (qPow (qConst 2) l).1.width≤l+2 := by
  apply (qPow_spec (qConst 2) l).1.2
  rw [(qPow_spec (qConst 2) l).2,qConst_read]
  have E : (2:ℚ)^l=((2^l:ℕ):ℚ):=by push_cast;rfl
  rw [E,Within,Rat.num_natCast,Rat.den_natCast]
  simp only [Int.natAbs_natCast]
  constructor
  · exact Nat.pow_lt_pow_right (by decide) (by omega)
  · exact Nat.one_lt_pow (by omega) (by decide)

theorem qUnit_mono (a b : ℕ) (h : a≤b) : qUnit a≤qUnit b := by
  unfold qUnit
  gcongr

theorem qPowTwo_work (l : ℕ) : (qPow (qConst 2) l).2≤1+l*(qUnit (l+3)+4) := by
  induction l with
  | zero=>rfl
  | succ l ih=>
    have H:=qPowTwo_width l
    have B : (qConst 2).1.width≤l+3:=(bitsOf_width (show Within 3 (2:ℚ) by norm_num [Within])).trans (by omega)
    have C:=mulQ_work (qPow (qConst 2) l).1 (qConst 2).1 (H.trans (by omega : l+2≤l+3)) B
    have Q:=qUnit_mono (l+3) (l+1+3) (by omega)
    have I : 1+l*(qUnit (l+3)+4)≤1+l*(qUnit (l+1+3)+4):=
      Nat.add_le_add_left (Nat.mul_le_mul_left l (Nat.add_le_add_right Q 4)) 1
    change (qPow (qConst 2) l).2+1+(mulQ (qPow (qConst 2) l).1 (qConst 2).1).2+3≤_
    rw [Nat.succ_mul]
    omega

#print axioms qPowTwo_width
#print axioms qPowTwo_work
end KiwiLean.R412.BitWork
