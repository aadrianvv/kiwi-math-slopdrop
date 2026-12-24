import KiwiLean.S0047.BaseCover8Join008
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
theorem verified_regular_8 : Cut.CyclicRegularLevel 8 :=
  level_of_tree (h:=6) (by decide) bb8_0000 sbb8_0000 cbb8_0000
#print axioms verified_regular_8
end
end KiwiLean.S0047.BaseCert
