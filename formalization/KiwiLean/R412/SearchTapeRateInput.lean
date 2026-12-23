import KiwiLean.R412.SearchTapeClockRates
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact PrivateGrid Adaptive Adaptive.ExactLP Clock.ExactClock
variable {X I:Type} {m M N:ℕ} [Fintype X] [DecidableEq X]
/-- Extract the semantic common-width input from the actual written
primitive fields. No external bit-size certificate about the realized
clock trajectory is needed. -/
theorem ClockCart.inputBits_of_rates (p:ClockCart X I m) (y:TapeRow m) (Q:Kit X I M N m)
    (R:p.Reads y Q) (w k s:ℕ) (W:p.RawRates y N M w k) (B:Coeffs y s):
    Q.InputBits (w+s+1):=by
  have rc {v:QRead} {z:ℚ} (h:GoodRead v z) (vW:v.1.width≤w):Short (w+s+1) z:=
    h.2 ▸ (raw_short _ vW).mono (by omega)
  refine ⟨?_,?_,rc R.base (W.ink 0 (Nat.zero_le _) .K).1,rc R.bound (W.ink 0 (Nat.zero_le _) .b).1,
    fun j hj=>rc (R.scales j hj) (W.ink j hj .scale).1,?_,?_⟩
  · rw [←R.xs];exact R.cover
  · intro i;rw [←R.vals];exact (B i).mono (by omega)
  · intro j hj x z;exact rc (R.profile j hj x z) (W.profile j hj x z).1
  intro i hi;have e: i∈p.names:=(R.names i).mpr hi;exact rc (R.mass i e) (W.mass i e).1

#print axioms ClockCart.inputBits_of_rates
end KiwiLean.R412.BitWork
