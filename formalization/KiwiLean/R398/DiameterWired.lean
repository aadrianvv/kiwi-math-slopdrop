import KiwiLean.R398.PolygonTransfer
import KiwiLean.R398.WiredNormalize

/-! Join the polygon/diameter deduction to the wired comparison proof.
The explicit earlier-scale wired estimates are still hypotheses. -/

open Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

namespace KiwiLean.R398

theorem diameter_of_wiredPower {η : ℝ} (hη : 0 < η) (h : Arm.WiredPower η) :
    ∃ c cdiam : ℝ, 0 < c ∧ 0 < cdiam ∧ Arm.UniformPrefactor c η ∧
      Arm.DiskPrefactor c (min η 1) ∧
      Tendsto (fun n : ℕ => gridCoefficient (n^2) (polygonCoefficient c n)) atTop (𝓝 cdiam) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48)*criticalLaw.real {ω | ENNReal.ofReal r < euclideanDiameter ω}/cdiam-1| ≤
          C*(log (log r)/log r)^2 :=
  diameter_of_ratioPower hη (Arm.ratio_of_wired hη h)

#print axioms diameter_of_wiredPower

end KiwiLean.R398
