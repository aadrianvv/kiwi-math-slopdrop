import KiwiLean.S0047.EnlargedAdaptiveNumbers
/-! Bounded exact index 16 arithmetic, radii 9 through 12. -/
namespace KiwiLean.S0047.Adaptive
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem radii_16_9_12 (r : ℕ) (lower : 9 ≤ r) (upper : r ≤ 12) : numericR 16 r = true := by
  interval_cases r <;> decide +kernel
#print axioms radii_16_9_12
end KiwiLean.S0047.Adaptive
