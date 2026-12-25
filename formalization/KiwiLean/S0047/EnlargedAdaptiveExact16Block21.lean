import KiwiLean.S0047.EnlargedAdaptiveNumbers
/-! Bounded exact index 16 arithmetic, radii 21 through 24. -/
namespace KiwiLean.S0047.Adaptive
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem radii_16_21_24 (r : ℕ) (lower : 21 ≤ r) (upper : r ≤ 24) : numericR 16 r = true := by
  interval_cases r <;> decide +kernel
#print axioms radii_16_21_24
end KiwiLean.S0047.Adaptive
