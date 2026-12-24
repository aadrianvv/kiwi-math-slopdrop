import KiwiLean.R412.SearchTerminalLimits
import KiwiLean.R412.SearchTerminalRateCost

/-! Numeric headers are actual finite counts; the logarithm loops at
most the finite product of the number of named tests and vertices. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing.Diagram.Search.StaticMeter
def logPlusBill (t : ℕ) := 2*4+1+(2*(t+1)+4+(t+1)*logTick 4 (t+1))+4+(t+1)+3

theorem floorLogPlus_work (t : ℕ) :
    (floorLogPlus t).1≤t+1 ∧ (floorLogPlus t).2≤logPlusBill t := by
  have H : (floorLogPlus t).1≤t+1:=by rw [floorLogPlus_read];exact Nat.add_le_add_right (Nat.log_le_self ..) 1
  have S : (ceilingLog 4 (t+1)).1≤t+1:=(le_max_right ..).trans H
  have C:=ceilingLog_work 4 (t+1)
  exact ⟨H,by unfold floorLogPlus logPlusBill;dsimp only;omega⟩

theorem depthWord_work (tests points extra : ℕ) :
    let t:=2*tests*points
    let d:=floorLogPlus t
    let R:=intTape (d.1+extra,d.2+extra+2)
    R.1.width≤t+1+extra+2 ∧
    R.2 ≤ intTapeBill (t+1+extra) (logPlusBill t+extra+2) := by
  dsimp only
  have H:=floorLogPlus_work (2*tests*points)
  have E:=intTape_work ((floorLogPlus (2*tests*points)).1+extra,(floorLogPlus (2*tests*points)).2+extra+2)
    (2*tests*points+1+extra) (logPlusBill (2*tests*points)+extra+2)
    (Nat.add_le_add_right H.1 extra) (Nat.add_le_add_right (Nat.add_le_add_right H.2 extra) 2)
  exact E

#print axioms floorLogPlus_work
#print axioms depthWord_work
end KiwiLean.R412.BitWork
