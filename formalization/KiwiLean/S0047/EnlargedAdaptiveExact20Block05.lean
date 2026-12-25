import KiwiLean.S0047.EnlargedAdaptiveNumbers
/-! Bounded exact index 20 arithmetic, radii 5 through 8. -/
namespace KiwiLean.S0047.Adaptive
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem radii_20_5_8 (r : ℕ) (lower : 5 ≤ r) (upper : r ≤ 8) : numericR 20 r = true := by
  interval_cases r <;> decide +kernel
#print axioms radii_20_5_8
end KiwiLean.S0047.Adaptive
