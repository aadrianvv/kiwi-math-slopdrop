import KiwiLean.S0047.EnlargedAdaptiveTwelveDefinitions
namespace KiwiLean.S0047.Adaptive
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem twelve_checks_1_3 (r:ℕ) (lower:1≤r) (upper:r≤3):
    (checkTwelveR false r && checkTwelveR true r)=true:=by
  interval_cases r <;>decide +kernel
#print axioms twelve_checks_1_3
end KiwiLean.S0047.Adaptive
