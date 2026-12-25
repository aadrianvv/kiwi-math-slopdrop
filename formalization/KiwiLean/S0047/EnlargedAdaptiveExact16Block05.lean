import KiwiLean.S0047.EnlargedAdaptiveNumbers
/-! Bounded exact index 16 arithmetic, radii 5 through 8. -/
namespace KiwiLean.S0047.Adaptive
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem radii_16_5_8 (r : ℕ) (lower : 5 ≤ r) (upper : r ≤ 8) : numericR 16 r = true := by
  interval_cases r <;> decide +kernel
#print axioms radii_16_5_8
end KiwiLean.S0047.Adaptive
