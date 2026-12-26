import KiwiLean.S0047.BaseSigned3_000
import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.FiniteCyclicGuard

namespace KiwiLean.S0047.BaseCert.Six
noncomputable section
open OAI.Saxl Cut
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def exceptions : List (List ℕ) := [
  [5,5,3,2,2,2,2],
  [6,4,3,2,2,2,2],
  [6,5,2,2,2,2,2],
  [7,3,3,2,2,2,2],
  [7,4,2,2,2,2,2],
  [8,3,2,2,2,2,2],
  [5,4,4,2,2,2,2],
  [3,3,3,3,3,3,3],
  [4,3,3,3,3,3,2],
  [5,3,3,3,3,2,2],
  [6,3,3,3,2,2,2],
  [4,4,3,3,3,2,2],
  [5,4,3,3,2,2,2],
  [4,4,4,3,2,2,2],
  [9,2,2,2,2,2,2],
  [3,3,3,3,3,2,2,1,1],
  [3,3,3,3,3,2,2,2],
  [3,3,3,3,3,3,1,1,1],
  [3,3,3,3,3,3,2,1],
  [4,3,3,3,3,2,2,1],
  [4,3,3,3,3,3,1,1],
  [4,4,2,2,2,2,2,1,1,1],
  [4,4,2,2,2,2,2,2,1],
  [4,4,3,2,2,2,2,1,1],
  [4,4,3,2,2,2,2,2],
  [4,4,3,3,2,2,2,1],
  [4,4,4,2,2,2,2,1],
  [5,4,2,2,2,2,2,1,1],
  [5,4,2,2,2,2,2,2],
  [5,5,2,2,2,2,2,1],
  [5,4,3,2,2,2,2,1],
  [2,2,2,2,2,2,2,2,2,2,1],
  [6,2,2,2,2,2,2,1,1,1],
  [6,2,2,2,2,2,2,2,1],
  [6,3,2,2,2,2,2,1,1],
  [6,3,2,2,2,2,2,2],
  [6,4,2,2,2,2,2,1],
  [6,3,3,2,2,2,2,1],
  [7,2,2,2,2,2,2,1,1],
  [7,2,2,2,2,2,2,2],
  [7,3,2,2,2,2,2,1],
  [8,2,2,2,2,2,2,1]]

theorem extra1 : CodeSupport 4 [8,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)

theorem extra2 : CodeSupport 4 [7,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)

#print axioms extra2
end
end KiwiLean.S0047.BaseCert.Six
