import KiwiLean.S0047.EnlargedAdaptiveFourteenDefinitions
namespace KiwiLean.S0047.Adaptive
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem fourteen_checks_19_21 (r:ℕ) (lower:19≤r) (upper:r≤21):
    (checkFourteenR false r && checkFourteenR true r)=true:=by
  interval_cases r <;>decide +kernel
#print axioms fourteen_checks_19_21
end KiwiLean.S0047.Adaptive
