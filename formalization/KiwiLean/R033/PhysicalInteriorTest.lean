import KiwiLean.R033.FourDiskApprox
import KiwiLean.R033.SpliceCentered

/-! The intermediate band between the two compact endpoint tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

def physicalInteriorTest (F : FBM (1/2)) (n : ℕ) (J : ℝ) : Set (Fin 3 → DyadicWorld F) :=
  {z | ∀ rev : Bool, ∀ x : ℝ, exp (-1/(2*exp J)) ≤ |x| →
    |x| ≤ exp (-(exp J / terminalScale n)) →
    (kac (n+1) (orderedDegree F n rev z)).eval x < 0}

end KiwiLean.R033
