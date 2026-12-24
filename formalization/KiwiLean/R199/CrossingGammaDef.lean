import KiwiLean.R199.CrossingScales

/-!
# R199: the comparison curve on the interval [2a,1+a]
-/

namespace KiwiLean.R199.Crossing

noncomputable def gamma (t : ℝ) := 4*Hall.H (t/a-1)

end KiwiLean.R199.Crossing
