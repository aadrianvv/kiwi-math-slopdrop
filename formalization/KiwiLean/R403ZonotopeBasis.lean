import KiwiLean.R403ZonotopeSufficiency
import KiwiLean.R403Conventions

/-! # R403: zonotope sufficiency in the exact frequency convention -/

set_option autoImplicit false

open Set Module MeasureTheory
noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E}

/-- Every full-dimensional zonotope has an exponential Riesz basis
for the whole body, with the frequencies in cycles rather than radians. -/
theorem exponentialRieszBasis_of_zonotope (hd : 2 ≤ finrank ℝ E)
    (hi : (interior K).Nonempty) (hz : IsZonotope K) :
    HasExponentialRieszBasis K :=
  hasExponentialRieszBasis_iff_angular.mpr (exponentialBasis_of_zonotope volume hd hi hz)

/-- The sufficiency implication of the three-dimensional characterization. -/
theorem exponentialRieszBasis_of_zonotope_three (hd : finrank ℝ E = 3)
    (hi : (interior K).Nonempty) (hz : IsZonotope K) :
    HasExponentialRieszBasis K :=
  exponentialRieszBasis_of_zonotope (by omega) hi hz

end KiwiLean.R403
