import KiwiLean.S0005.AxisEquation
import KiwiLean.S0005.AxisPoles

/-! # Unconditional Gaussian inputs for scalar recovery -/
namespace KiwiLean.S0005.Axis.Polar
open MeasureTheory ProbabilityTheory
set_option autoImplicit false

theorem heat {d : ℕ} (hd : 2 ≤ d) {e : Space d} (he : ‖e‖ = 1) : Heat e where
  unit := he
  nonzero := by
    let j : Fin d := ⟨0,by omega⟩
    filter_upwards [no_atom j 0] with v hv
    exact fun h => hv (by simp [h])
  interior := interior hd he
  equation := fun i z _ hs => equation hd he i z hs

#print axioms heat
end KiwiLean.S0005.Axis.Polar
