import KiwiLean.R398.OneArmViaCardy
import KiwiLean.R398.KSMarkedCardy
import KiwiLean.R398.DiameterPaperGrid
import KiwiLean.R398.GraphArmPrefactor

/-!
# Absolute one-arm and cluster-diameter asymptotics

The arm is from the unconditioned origin to an inner site touching
the exterior. The same lattice constant gives both radius laws,
with the graph-ball conformal factor for shortest-path distance.

For diameter, n counts pairs of opposite directions. The displayed
grid has exactly (2n)² levels, as in the manuscript for 2n directions.
No crossing estimate or conformal-map existence is a hypothesis.
-/

namespace KiwiLean.R398

open KiwiLean.R404.Triangular Filter Real
open Arm Arm.Transform Arm.Transform.Stop.Peel
open scoped ENNReal Topology

theorem sharpOneArm :
    ∃ η cstar cdiam : ℝ, 0 < η ∧ 0 < cstar ∧ 0 < cdiam ∧ UniformPrefactor cstar η ∧
      DiskPrefactor cstar (min η 1) ∧ GraphPrefactor cstar (min η 1) ∧
      Tendsto (fun n : ℕ => gridCoefficient ((2*n)^2) (polygonCoefficient cstar n)) atTop (𝓝 cdiam) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48)*criticalLaw.real {ω | ENNReal.ofReal r < euclideanDiameter ω}/cdiam-1| ≤
          C*(log (log r)/log r)^2 ∧
        |r^((5:ℝ)/48)*criticalLaw.real (eitherColorDiameterEvent r)/(2*cdiam)-1| ≤
          C*(log (log r)/log r)^2 := by
  obtain ⟨η,c,d,hη,hc,hd,all,disk,lim,diam⟩ :=
    oneArm_diameter_of_Cardy markedCardy
  exact ⟨η,c,d,hη,hc,hd,all,disk,graphPrefactor_of_uniform hc hη all,
    paperGrid_limit hc hη all lim,diam⟩

end KiwiLean.R398
