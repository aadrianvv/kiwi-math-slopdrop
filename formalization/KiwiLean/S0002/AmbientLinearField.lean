import KiwiLean.S0002.PhysicalCoefficients
import KiwiLean.S0002.RadialPullback
/-! The true first ambient differential along the physical co-moving frame. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Pullback
def Triple.lin (T : Triple) (c : RoundSpeedLoop E) (t : ℝ) :=
  fderiv ℝ fEuclidean (T.ePos t) (c.curve t-T.ePos t)-
  fderiv ℝ fEuclidean (T.eVel t) (deriv c.curve t-T.eVel t)

#print axioms Triple.lin
end
end KiwiLean.S0002.PhysicalFourier
