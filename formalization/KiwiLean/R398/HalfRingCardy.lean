import KiwiLean.R398.HalfRingComplete
import KiwiLean.R398.HalfRingResult

/-!
# Reduction to finite-domain disk charts and the marked Cardy estimate

No separate blocker, gluing probability or escape input remains.
The two displayed analytic hypotheses are not proved here.
-/

namespace KiwiLean.R398

open KiwiLean.R404.Triangular Filter Real
open Arm Arm.Transform Arm.Transform.Stop.Peel
open scoped ENNReal Topology

theorem oneArm_diameter_of_marked_Cardy (charts : DomainCharts) (tests : MarkedCardy) :
    ∃ η cstar cdiam : ℝ, 0 < η ∧ 0 < cstar ∧ 0 < cdiam ∧ UniformPrefactor cstar η ∧
      DiskPrefactor cstar (min η 1) ∧
      Tendsto (fun n : ℕ => gridCoefficient (n^2) (polygonCoefficient cstar n)) atTop (𝓝 cdiam) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48)*criticalLaw.real {ω | ENNReal.ofReal r < euclideanDiameter ω}/cdiam-1| ≤
          C*(log (log r)/log r)^2 ∧
        |r^((5:ℝ)/48)*criticalLaw.real (eitherColorDiameterEvent r)/(2*cdiam)-1| ≤
          C*(log (log r)/log r)^2 :=
  oneArm_diameter_of_canonical_Cardy charts tests uniformBankChains

end KiwiLean.R398

