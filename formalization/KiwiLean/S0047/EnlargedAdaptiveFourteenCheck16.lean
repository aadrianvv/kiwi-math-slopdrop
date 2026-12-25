import KiwiLean.S0047.EnlargedAdaptiveFourteenDefinitions
namespace KiwiLean.S0047.Adaptive
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem fourteen_checks_16_18 (r:ℕ) (lower:16≤r) (upper:r≤18):
    (checkFourteenR false r && checkFourteenR true r)=true:=by
  interval_cases r <;>decide +kernel
#print axioms fourteen_checks_16_18
end KiwiLean.S0047.Adaptive
