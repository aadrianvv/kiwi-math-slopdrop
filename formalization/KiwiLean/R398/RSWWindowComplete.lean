import KiwiLean.R398.CircuitGeometryComplete
import KiwiLean.R398.RSWStripProbability

/-! No separate wide-window crossing input is needed for either
ranked asymptotic. The remaining analytic input is the actual lattice
transform and the remaining RSW assumptions are ordinary fixed-aspect
attachments and the open annular search circuit. -/

namespace KiwiLean.R398

open Filter Set Real MeasureTheory
open KiwiLean.R404.Triangular
open scoped ENNReal Classical Topology
noncomputable section

theorem oneArm_diameter_of_transform_attach_and_searchRSW {c p u : ℝ} (hc : 0 < c)
    (power : Arm.Transform.TransformPower c) (attach : Arm.AttachmentRSW p)
    (search : Arm.AnnularSearchRSW u) :
    ∃ η cstar cdiam : ℝ, 0 < η ∧ 0 < cstar ∧ 0 < cdiam ∧ Arm.UniformPrefactor cstar η ∧
      Arm.DiskPrefactor cstar (min η 1) ∧
      Tendsto (fun n : ℕ => gridCoefficient (n^2) (polygonCoefficient cstar n)) atTop (𝓝 cdiam) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48)*criticalLaw.real {ω | ENNReal.ofReal r < euclideanDiameter ω}/cdiam-1| ≤
          C*(log (log r)/log r)^2 ∧
        |r^((5:ℝ)/48)*criticalLaw.real (eitherColorDiameterEvent r)/(2*cdiam)-1| ≤
          C*(log (log r)/log r)^2 :=
  oneArm_diameter_of_transform_unconditionedRSW hc power attach attach.windowCrossRSW search

#print axioms oneArm_diameter_of_transform_attach_and_searchRSW

end
end KiwiLean.R398

