import KiwiLean.R404.Dec23GPSLocalImportant

noncomputable section
open Real Set Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSLocal
def angularRisk (i : Site) (t : ℕ) (keep : Config → Set Site) : Set (Config × Config) :=
  {p | i∉keep p.1 ∧ developing i t p.1 p.2}
theorem meas_angularRisk (i : Site) (t : ℕ) {keep : Config → Set Site} (meas : ∀j,MeasurableSet {w | j∈keep w}) :
    MeasurableSet (angularRisk i t keep) := (measurable_fst (meas i).compl).inter (developing_meas i t)

#print axioms meas_angularRisk
end KiwiLean.R404.Triangular.GPSPlane
