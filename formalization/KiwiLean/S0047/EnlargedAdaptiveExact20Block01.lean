import KiwiLean.S0047.EnlargedAdaptiveNumbers
/-! Bounded exact index 20 arithmetic, radii 1 through 4. -/
namespace KiwiLean.S0047.Adaptive
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem radii_20_1_4 (r : ℕ) (lower : 1 ≤ r) (upper : r ≤ 4) : numericR 20 r = true := by
  interval_cases r <;> decide +kernel
#print axioms radii_20_1_4
end KiwiLean.S0047.Adaptive
