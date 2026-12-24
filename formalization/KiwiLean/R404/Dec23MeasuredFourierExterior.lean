import KiwiLean.R404.Dec23NativePhysicalExterior
import KiwiLean.R404.Dec23MeasuredReferenceUnits
import KiwiLean.R404.Dec23GeometryFourierUpper
/-! Purely physical joint geometric measurements (two-color strips and
actual short arms) and the true minority-cutoff crossing laws produce
every exterior weight for the individual Bernoulli cluster atom. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Real Filter MeasureTheory KiwiLean.R398.Arm
open scoped Topology ENNReal

theorem all_powers_from_measured_unit {a q k U:ℝ}(G:JointFisherGeometry 1 1 a q k U)(crossing:OffCriticalCrossingDecay):
    RawPhysicalExteriorPowers:=
  native_exterior_of_rectangle_and_first (G.reference_inputs_of_measured_unit crossing)
    (uniform_local_upper_of_actual_geometry zero_le_one G 1 zero_lt_one)

#print axioms all_powers_from_measured_unit
end KiwiLean.R404.Triangular.RecordCross
end
