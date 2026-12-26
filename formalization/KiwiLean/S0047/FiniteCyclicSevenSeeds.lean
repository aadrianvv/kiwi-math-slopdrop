import KiwiLean.S0047.BaseSigned3_000
import KiwiLean.S0047.BaseSigned4_000
import KiwiLean.S0047.FiniteCyclicGuard

namespace KiwiLean.S0047.BaseCert.Seven
noncomputable section
open OAI.Saxl Cut
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def exceptions : List (List ℕ) := [
  [5,5,2,2,2,2,2,2,2,2,1,1],
  [5,5,2,2,2,2,2,2,2,2,2],
  [5,5,3,2,2,2,2,2,2,2,1],
  [6,5,2,2,2,2,2,2,2,2,1],
  [6,5,3,2,2,2,2,2,2,2],
  [6,6,2,2,2,2,2,2,2,2],
  [5,5,3,3,2,2,2,2,2,2],
  [3,3,3,3,3,3,3,3,3,1],
  [4,3,3,3,3,3,3,3,3],
  [7,2,2,2,2,2,2,2,2,2,2,1],
  [5,5,4,2,2,2,2,2,2,2]]

theorem extra1 : CodeSupport 5 [9,3,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)

theorem extra2 : CodeSupport 5 [10,3,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)

theorem extra3 : CodeSupport 5 [10,3,2] false :=
  horizontalCode (m:=4) (by decide +kernel) bs4_0025 (by decide +kernel)

theorem extra4 : CodeSupport 5 [11,2,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)

theorem extra5 : CodeSupport 5 [12,2,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)

theorem extra6 : CodeSupport 5 [9,3,3] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)

theorem extra7 : CodeSupport 5 [13,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)

theorem extra8 : CodeSupport 5 [7,6,2] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)

theorem extra9 : CodeSupport 5 [5,5,1,1,1,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true

theorem extra10 : CodeSupport 5 [5,5,1,1,1,1,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false

theorem extra11 : CodeSupport 5 [8,4,1,1,1] true :=
  domCode (by decide) (by decide +kernel) (by decide +kernel)

theorem extra12 : CodeSupport 5 [5,3,2,2,1,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true

theorem extra13 : CodeSupport 5 [5,3,2,2,1,1,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false

theorem extra14 : CodeSupport 5 [4,4,4,2,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true

theorem extra15 : CodeSupport 5 [4,4,4,2,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false

theorem extra16 : CodeSupport 5 [5,4,2,1,1,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true

theorem extra17 : CodeSupport 5 [5,4,2,1,1,1,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false

theorem extra18 : CodeSupport 5 [4,3,3,2,1,1,1] true :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) true

theorem extra19 : CodeSupport 5 [4,3,3,2,1,1,1] false :=
  fourCode (m:=3) (by decide) (by decide +kernel) (fun | true=>bs3_0002 | false=>bs3_0003) (by decide +kernel) false

#print axioms extra19
end
end KiwiLean.S0047.BaseCert.Seven
