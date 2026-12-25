import KiwiLean.S0047.EnlargedAdaptiveExact16Block01
import KiwiLean.S0047.EnlargedAdaptiveExact16Block05
import KiwiLean.S0047.EnlargedAdaptiveExact16Block09
import KiwiLean.S0047.EnlargedAdaptiveExact16Block13
import KiwiLean.S0047.EnlargedAdaptiveExact16Block17
import KiwiLean.S0047.EnlargedAdaptiveExact16Block21
import KiwiLean.S0047.EnlargedAdaptiveExact16Block25
namespace KiwiLean.S0047.Adaptive
theorem all_radii_16 : numericM 16 = true := by
  unfold numericM
  apply List.all_eq_true.mpr
  intro t ht
  have R := List.mem_range.mp ht
  change t < 26 at R
  change numericR 16 (t + 1) = true
  by_cases b4 : t < 4
  · exact radii_16_1_4 _ (by omega) (by omega)
  by_cases b8 : t < 8
  · exact radii_16_5_8 _ (by omega) (by omega)
  by_cases b12 : t < 12
  · exact radii_16_9_12 _ (by omega) (by omega)
  by_cases b16 : t < 16
  · exact radii_16_13_16 _ (by omega) (by omega)
  by_cases b20 : t < 20
  · exact radii_16_17_20 _ (by omega) (by omega)
  by_cases b24 : t < 24
  · exact radii_16_21_24 _ (by omega) (by omega)
  exact radii_16_25_26 _ (by omega) (by omega)
#print axioms all_radii_16
end KiwiLean.S0047.Adaptive
