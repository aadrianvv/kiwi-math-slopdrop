import KiwiLean.S0047.EnlargedAdaptiveNumbers
/-! Bounded exact index 16 arithmetic, radii 25 through 26. -/
namespace KiwiLean.S0047.Adaptive
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem radii_16_25_26 (r : ℕ) (lower : 25 ≤ r) (upper : r ≤ 26) : numericR 16 r = true := by
  interval_cases r <;> decide +kernel
#print axioms radii_16_25_26
end KiwiLean.S0047.Adaptive
