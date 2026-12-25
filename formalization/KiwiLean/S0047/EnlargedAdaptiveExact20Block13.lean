import KiwiLean.S0047.EnlargedAdaptiveNumbers
/-! Bounded exact index 20 arithmetic, radii 13 through 16. -/
namespace KiwiLean.S0047.Adaptive
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem radii_20_13_16 (r : ℕ) (lower : 13 ≤ r) (upper : r ≤ 16) : numericR 20 r = true := by
  interval_cases r <;> decide +kernel
#print axioms radii_20_13_16
end KiwiLean.S0047.Adaptive
