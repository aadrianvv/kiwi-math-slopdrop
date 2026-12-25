import KiwiLean.S0047.EnlargedAdaptiveExact18Block01
import KiwiLean.S0047.EnlargedAdaptiveExact18Block05
import KiwiLean.S0047.EnlargedAdaptiveExact18Block09
import KiwiLean.S0047.EnlargedAdaptiveExact18Block13
import KiwiLean.S0047.EnlargedAdaptiveExact18Block17
import KiwiLean.S0047.EnlargedAdaptiveExact18Block21
import KiwiLean.S0047.EnlargedAdaptiveExact18Block25
import KiwiLean.S0047.EnlargedAdaptiveExact18Block29
namespace KiwiLean.S0047.Adaptive
theorem all_radii_18 : numericM 18 = true := by
  unfold numericM
  apply List.all_eq_true.mpr
  intro t ht
  have R := List.mem_range.mp ht
  change t < 29 at R
  change numericR 18 (t + 1) = true
  by_cases b4 : t < 4
  · exact radii_18_1_4 _ (by omega) (by omega)
  by_cases b8 : t < 8
  · exact radii_18_5_8 _ (by omega) (by omega)
  by_cases b12 : t < 12
  · exact radii_18_9_12 _ (by omega) (by omega)
  by_cases b16 : t < 16
  · exact radii_18_13_16 _ (by omega) (by omega)
  by_cases b20 : t < 20
  · exact radii_18_17_20 _ (by omega) (by omega)
  by_cases b24 : t < 24
  · exact radii_18_21_24 _ (by omega) (by omega)
  by_cases b28 : t < 28
  · exact radii_18_25_28 _ (by omega) (by omega)
  exact radii_18_29_29 _ (by omega) (by omega)
#print axioms all_radii_18
end KiwiLean.S0047.Adaptive
