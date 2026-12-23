import KiwiLean.R404.Dec23GPSFiniteFeeLens
import KiwiLean.R404.Dec23GPSFiniteRecurrence

noncomputable section
open Real Set Function Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

theorem actual_finite_fee (p q:Bias):finiteFee p q:=by
  intro s S t T st op out
  exact finite_three_zone_recurrence st op out (fun z=>2^idx z) idx_control p q

#print axioms actual_finite_fee
end KiwiLean.R404.Triangular.GPSLocal
