import KiwiLean.R398.RSWWindowComplete
import KiwiLean.R398.RSWAnnularProbability

/-! Only one ordinary crossing bound besides the lattice transform.
All exact circuit, long-window and common-circuit coupling inputs
are now consequences of that single fixed-aspect RSW instance. -/

namespace KiwiLean.R398

open Filter Set Real MeasureTheory
open KiwiLean.R404.Triangular
open scoped ENNReal Classical Topology
noncomputable section

theorem oneArm_diameter_of_transform_stripRSW {c p : ℝ} (hc : 0 < c)
    (power : Arm.Transform.TransformPower c) (strip : Arm.StripRSW p) :
    ∃ η cstar cdiam : ℝ, 0 < η ∧ 0 < cstar ∧ 0 < cdiam ∧ Arm.UniformPrefactor cstar η ∧
      Arm.DiskPrefactor cstar (min η 1) ∧
      Tendsto (fun n : ℕ => gridCoefficient (n^2) (polygonCoefficient cstar n)) atTop (𝓝 cdiam) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48)*criticalLaw.real {ω | ENNReal.ofReal r < euclideanDiameter ω}/cdiam-1| ≤
          C*(log (log r)/log r)^2 ∧
        |r^((5:ℝ)/48)*criticalLaw.real (eitherColorDiameterEvent r)/(2*cdiam)-1| ≤
          C*(log (log r)/log r)^2 := by
  obtain ⟨q, search⟩ := strip.annularSearch
  exact oneArm_diameter_of_transform_attach_and_searchRSW hc power strip.attachment search

#print axioms oneArm_diameter_of_transform_stripRSW

end
end KiwiLean.R398

