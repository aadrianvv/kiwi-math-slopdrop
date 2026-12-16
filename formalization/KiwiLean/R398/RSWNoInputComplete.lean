import KiwiLean.R398.StripRSWUnconditional

/-! The full discrete probability and geometry, including the
ordinary strip RSW bound, now supply their original interfaces.
The quantitative lattice transform estimate is the sole premise
beyond positivity of its leading constant. -/

namespace KiwiLean.R398

open Filter Set Real MeasureTheory
open KiwiLean.R404.Triangular
open scoped ENNReal Classical Topology
noncomputable section

theorem oneArm_diameter_of_lattice_transform {c : ℝ} (hc : 0 < c)
    (power : Arm.Transform.TransformPower c) :
    ∃ η cstar cdiam : ℝ, 0 < η ∧ 0 < cstar ∧ 0 < cdiam ∧ Arm.UniformPrefactor cstar η ∧
      Arm.DiskPrefactor cstar (min η 1) ∧
      Tendsto (fun n : ℕ => gridCoefficient (n^2) (polygonCoefficient cstar n)) atTop (𝓝 cdiam) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48)*criticalLaw.real {ω | ENNReal.ofReal r < euclideanDiameter ω}/cdiam-1| ≤
          C*(log (log r)/log r)^2 ∧
        |r^((5:ℝ)/48)*criticalLaw.real (eitherColorDiameterEvent r)/(2*cdiam)-1| ≤
          C*(log (log r)/log r)^2 := by
  obtain ⟨p, strip⟩ := Arm.critical_stripRSW
  exact oneArm_diameter_of_transform_stripRSW hc power strip

#print axioms oneArm_diameter_of_lattice_transform

end
end KiwiLean.R398

