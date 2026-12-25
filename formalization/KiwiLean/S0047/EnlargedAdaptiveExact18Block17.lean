import KiwiLean.S0047.EnlargedAdaptiveNumbers
/-! Bounded exact index 18 arithmetic, radii 17 through 20. -/
namespace KiwiLean.S0047.Adaptive
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem radii_18_17_20 (r : ℕ) (lower : 17 ≤ r) (upper : r ≤ 20) : numericR 18 r = true := by
  interval_cases r <;> decide +kernel
#print axioms radii_18_17_20
end KiwiLean.S0047.Adaptive
