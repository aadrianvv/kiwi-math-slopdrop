import KiwiLean.S0047.EnlargedAdaptiveNumbers
/-! Bounded exact index 18 arithmetic, radii 29 through 29. -/
namespace KiwiLean.S0047.Adaptive
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem radii_18_29_29 (r : ℕ) (lower : 29 ≤ r) (upper : r ≤ 29) : numericR 18 r = true := by
  interval_cases r; decide +kernel
#print axioms radii_18_29_29
end KiwiLean.S0047.Adaptive
