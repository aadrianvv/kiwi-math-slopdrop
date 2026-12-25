import KiwiLean.S0047.EnlargedAdaptiveFourteenDefinitions
namespace KiwiLean.S0047.Adaptive
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem fourteen_checks_4_6 (r:ℕ) (lower:4≤r) (upper:r≤6):
    (checkFourteenR false r && checkFourteenR true r)=true:=by
  interval_cases r <;>decide +kernel
#print axioms fourteen_checks_4_6
end KiwiLean.S0047.Adaptive
