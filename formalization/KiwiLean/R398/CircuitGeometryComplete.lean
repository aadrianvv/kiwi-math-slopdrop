import KiwiLean.R398.CircuitOuterFace
import KiwiLean.R398.OuterFaceCycle

/-! The shared envelope is now supplied by the unconditional
triangular outer-face-cycle theorem. -/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular

theorem annularExteriorGeometry : AnnularExteriorGeometry :=
  annularExteriorGeometry_of_outerFace simpleOuterFaceBoundary

theorem commonCircuitPower_of_RSW {p c γ : ℝ} (rs : AttachmentRSW p) (search : AnnularSearchRSW c)
    (γ0 : 0 < γ) (γ1 : γ < 1) : ∃ β : ℝ, 0 < β ∧ CommonCircuitPower γ β :=
  commonCircuitPower_of_annularRSW rs search annularExteriorGeometry γ0 γ1

end KiwiLean.R398.Arm

namespace KiwiLean.R398

open Filter Set Real MeasureTheory
open scoped ENNReal Classical Topology
noncomputable section

/-- The remaining hypotheses are only the exact lattice transform
and the ordinary unconditioned RSW events. Both the actual
common-circuit coupling and its exterior geometry are checked. -/
theorem oneArm_diameter_of_transform_unconditionedRSW {c p q u : ℝ} (hc : 0 < c)
    (power : Arm.Transform.TransformPower c) (attach : Arm.AttachmentRSW p)
    (wide : Arm.WindowCrossRSW q) (search : Arm.AnnularSearchRSW u) :
    ∃ η cstar cdiam : ℝ, 0 < η ∧ 0 < cstar ∧ 0 < cdiam ∧ Arm.UniformPrefactor cstar η ∧
      Arm.DiskPrefactor cstar (min η 1) ∧
      Tendsto (fun n : ℕ => gridCoefficient (n^2) (polygonCoefficient cstar n)) atTop (𝓝 cdiam) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48)*criticalLaw.real {ω | ENNReal.ofReal r < euclideanDiameter ω}/cdiam-1| ≤
          C*(log (log r)/log r)^2 ∧
        |r^((5:ℝ)/48)*criticalLaw.real (eitherColorDiameterEvent r)/(2*cdiam)-1| ≤
          C*(log (log r)/log r)^2 :=
  oneArm_diameter_of_transform_planarRSW hc power attach wide search Arm.annularExteriorGeometry

end
end KiwiLean.R398
