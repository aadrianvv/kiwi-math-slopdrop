import KiwiLean.R398.HalfRingTopo
import KiwiLean.R398.RSWNoInputComplete

/-! Composition of the independently verified CARDY local reduction,
the critical strip theorem, the conformal transform analysis, and both
literal diameter-tail statements. The three displayed inputs are exact
and not asserted here. -/

namespace KiwiLean.R398

open KiwiLean.R404.Triangular Filter Real
open Arm Arm.Transform Arm.Transform.Stop.Peel
open scoped ENNReal Topology

theorem oneArm_diameter_of_canonical_Cardy (charts : DomainCharts) (tests : MarkedCardy)
    (chains : UniformBankChains) :
    ∃ η cstar cdiam : ℝ, 0 < η ∧ 0 < cstar ∧ 0 < cdiam ∧ UniformPrefactor cstar η ∧
      DiskPrefactor cstar (min η 1) ∧
      Tendsto (fun n : ℕ => gridCoefficient (n^2) (polygonCoefficient cstar n)) atTop (𝓝 cdiam) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48)*criticalLaw.real {ω | ENNReal.ofReal r < euclideanDiameter ω}/cdiam-1| ≤
          C*(log (log r)/log r)^2 ∧
        |r^((5:ℝ)/48)*criticalLaw.real (eitherColorDiameterEvent r)/(2*cdiam)-1| ≤
          C*(log (log r)/log r)^2 := by
  obtain ⟨c,hc,power⟩ := transform_of_local charts tests (ringGap_of_chains chains)
  exact oneArm_diameter_of_lattice_transform hc power

#print axioms oneArm_diameter_of_canonical_Cardy

end KiwiLean.R398

