import KiwiLean.R398.MacroscopicDisk
import KiwiLean.R398.MesoscopicRate

/-! Quantitative lattice one-arm and literal Euclidean diameter from the
remaining probabilistic inputs. The mesoscopic smoothing, rough upper
and lower comparisons, clearance, absolute normalization and diameter
transfer are all proved in the imported modules. -/

namespace KiwiLean.R398

open Filter MeasureTheory Real Set
open KiwiLean.R404.Triangular
open scoped ENNReal Topology
noncomputable section

/-- Domain and Euclidean-radius prefactors, plus the white-origin and
either-color literal diameter asymptotics. The remaining inputs are
the actual lattice transform approximation (14), common-circuit
coupling (17), and ordinary LSW and RSW. -/
theorem oneArm_diameter_of_transform {c p : ℝ} (hc : 0 < c)
    (power : Arm.Transform.TransformPower c)
    (hrs : Arm.AttachmentRSW p) (hLSW : Arm.DiskArmPower)
    (pairs : ∀ γ ∈ Ioo (0:ℝ) 1, ∃ β : ℝ, 0 < β ∧ Arm.CommonCircuitPower γ β) :
    ∃ η cstar cdiam : ℝ, 0 < η ∧ 0 < cstar ∧ 0 < cdiam ∧ Arm.UniformPrefactor cstar η ∧
      Arm.DiskPrefactor cstar (min η 1) ∧
      Tendsto (fun n : ℕ => gridCoefficient (n^2) (polygonCoefficient cstar n)) atTop (𝓝 cdiam) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48)*criticalLaw.real {ω | ENNReal.ofReal r < euclideanDiameter ω}/cdiam-1| ≤
          C*(log (log r)/log r)^2 ∧
        |r^((5:ℝ)/48)*criticalLaw.real (eitherColorDiameterEvent r)/(2*cdiam)-1| ≤
          C*(log (log r)/log r)^2 := by
  have ht : Arm.MesoscopicTests := Arm.Transform.tests_of_transform hc power
  obtain ⟨η,hη,hw⟩ := Arm.wiredPower_of_mesoscopic_and_circuit hrs hLSW ht pairs
  obtain ⟨cstar,cdiam,hcs,hcd,hu,hd,hlim,C,hC,hbd⟩ := oneArm_diameter_of_wiredPower hη hw
  exact ⟨η,cstar,cdiam,hη,hcs,hcd,hu,hd,hlim,C,hC,hbd⟩

end
end KiwiLean.R398
