import KiwiLean.R398.DiameterColor
import KiwiLean.R398.WiredNormalize

/-! Composition at the actual wired §8 inputs, with the same prefactor
in the white and either-color diameter assertions. -/

namespace KiwiLean.R398

open Filter MeasureTheory Real
open KiwiLean.R404.Triangular
open scoped ENNReal Topology
noncomputable section

/-- Uniform one-arm and quantitative diameter prefactors from the
explicit wired comparison hypotheses. Those hypotheses comprise the
mesoscopic test, circuit coupling, attachment and rough annular bound,
not the comparable-domain ratio or either prefactor. -/
theorem oneArm_diameter_of_wiredPower {η : ℝ} (hη : 0 < η) (h : Arm.WiredPower η) :
    ∃ c cdiam : ℝ, 0 < c ∧ 0 < cdiam ∧ Arm.UniformPrefactor c η ∧
      Arm.DiskPrefactor c (min η 1) ∧
      Tendsto (fun n : ℕ => gridCoefficient (n^2) (polygonCoefficient c n)) atTop (𝓝 cdiam) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48)*criticalLaw.real {ω | ENNReal.ofReal r < euclideanDiameter ω}/cdiam-1| ≤
          C*(log (log r)/log r)^2 ∧
        |r^((5:ℝ)/48)*criticalLaw.real (eitherColorDiameterEvent r)/(2*cdiam)-1| ≤
          C*(log (log r)/log r)^2 := by
  obtain ⟨c,cd,hc,hcd,hu,hdisk,hlim,C,hC,hbd⟩ :=
    diameter_of_ratioPower hη (Arm.ratio_of_wired hη h)
  refine ⟨c,cd,hc,hcd,hu,hdisk,hlim,C,hC,?_⟩
  filter_upwards [hbd,eventually_ge_atTop (0:ℝ)] with r hbd hr
  refine ⟨hbd,?_⟩
  have he : {ω | ENNReal.ofReal r < euclideanDiameter ω} = diameterEvent r := by
    ext ω
    symm
    exact mem_diameterEvent (ω := ω) hr
  rw [he] at hbd
  rw [measureReal_eitherColorDiameterEvent hr]
  convert hbd using 1
  field_simp

end
end KiwiLean.R398
