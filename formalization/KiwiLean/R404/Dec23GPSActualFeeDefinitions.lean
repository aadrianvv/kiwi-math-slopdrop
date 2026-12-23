import KiwiLean.R404.Dec23GPSLocalCylinders

/-! The exact finite mesh shell fee and finite middle band index. -/
noncomputable section
open Real Set Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

def middleSites (S T : ℕ) := (finite_band 0 S T).toFinset
def shellFee (p q : Bias) (j : Site) (d s t : ℕ) : ℝ :=
  let P := ((siteLaw p).prod (siteLaw q)).real
  if 16≤d then q.val * P (armZone 0 s (d/8)) * P (armZone j 0 (d/8)) * P (armZone 0 (4*d) t)
  else q.val * P (armZone 0 (4*d) t)

end KiwiLean.R404.Triangular.GPSLocal
