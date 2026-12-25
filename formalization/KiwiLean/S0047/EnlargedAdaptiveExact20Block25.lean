import KiwiLean.S0047.EnlargedAdaptiveNumbers
/-! Bounded exact index 20 arithmetic, radii 25 through 28. -/
namespace KiwiLean.S0047.Adaptive
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem radii_20_25_28 (r : ℕ) (lower : 25 ≤ r) (upper : r ≤ 28) : numericR 20 r = true := by
  interval_cases r <;> decide +kernel
#print axioms radii_20_25_28
end KiwiLean.S0047.Adaptive
