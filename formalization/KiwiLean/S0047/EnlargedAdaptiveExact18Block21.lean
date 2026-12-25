import KiwiLean.S0047.EnlargedAdaptiveNumbers
/-! Bounded exact index 18 arithmetic, radii 21 through 24. -/
namespace KiwiLean.S0047.Adaptive
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem radii_18_21_24 (r : ℕ) (lower : 21 ≤ r) (upper : r ≤ 24) : numericR 18 r = true := by
  interval_cases r <;> decide +kernel
#print axioms radii_18_21_24
end KiwiLean.S0047.Adaptive
