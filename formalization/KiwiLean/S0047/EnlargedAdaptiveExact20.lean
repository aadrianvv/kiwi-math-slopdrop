import KiwiLean.S0047.EnlargedAdaptiveExact20Block01
import KiwiLean.S0047.EnlargedAdaptiveExact20Block05
import KiwiLean.S0047.EnlargedAdaptiveExact20Block09
import KiwiLean.S0047.EnlargedAdaptiveExact20Block13
import KiwiLean.S0047.EnlargedAdaptiveExact20Block17
import KiwiLean.S0047.EnlargedAdaptiveExact20Block21
import KiwiLean.S0047.EnlargedAdaptiveExact20Block25
import KiwiLean.S0047.EnlargedAdaptiveExact20Block29
namespace KiwiLean.S0047.Adaptive
theorem all_radii_20 : numericM 20 = true := by
  unfold numericM
  apply List.all_eq_true.mpr
  intro t ht
  have R := List.mem_range.mp ht
  change t < 32 at R
  change numericR 20 (t + 1) = true
  by_cases b4 : t < 4
  · exact radii_20_1_4 _ (by omega) (by omega)
  by_cases b8 : t < 8
  · exact radii_20_5_8 _ (by omega) (by omega)
  by_cases b12 : t < 12
  · exact radii_20_9_12 _ (by omega) (by omega)
  by_cases b16 : t < 16
  · exact radii_20_13_16 _ (by omega) (by omega)
  by_cases b20 : t < 20
  · exact radii_20_17_20 _ (by omega) (by omega)
  by_cases b24 : t < 24
  · exact radii_20_21_24 _ (by omega) (by omega)
  by_cases b28 : t < 28
  · exact radii_20_25_28 _ (by omega) (by omega)
  exact radii_20_29_32 _ (by omega) (by omega)
#print axioms all_radii_20
end KiwiLean.S0047.Adaptive
