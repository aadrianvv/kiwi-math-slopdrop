import KiwiLean.S0047.EnlargedAdaptiveNumbers
/-! Bounded exact index 20 arithmetic, radii 21 through 24. -/
namespace KiwiLean.S0047.Adaptive
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem radii_20_21_24 (r : ℕ) (lower : 21 ≤ r) (upper : r ≤ 24) : numericR 20 r = true := by
  interval_cases r <;> decide +kernel
#print axioms radii_20_21_24
end KiwiLean.S0047.Adaptive
