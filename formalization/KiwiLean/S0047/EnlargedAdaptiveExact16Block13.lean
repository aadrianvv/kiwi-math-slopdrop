import KiwiLean.S0047.EnlargedAdaptiveNumbers
/-! Bounded exact index 16 arithmetic, radii 13 through 16. -/
namespace KiwiLean.S0047.Adaptive
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem radii_16_13_16 (r : ℕ) (lower : 13 ≤ r) (upper : r ≤ 16) : numericR 16 r = true := by
  interval_cases r <;> decide +kernel
#print axioms radii_16_13_16
end KiwiLean.S0047.Adaptive
