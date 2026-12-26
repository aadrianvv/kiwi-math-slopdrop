import KiwiLean.S0003.GreenCriticalShells
import KiwiLean.S0003.GreenProductBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

namespace KiwiLean.S0003
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem greenFarCriticalIntegral (μ : Measure X) (x y : X) (C : ℝ)
    (hxy : 0 < dist x y) (p d J : ℕ) (hexp : 2*p=d)
    (growth : ∀ r : ℝ, 0 < r → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C*r^d)) :
    ∫⁻ z in boundedExterior x (2*dist x y) J,
      ENNReal.ofReal (inversePower p (dist z x)*inversePower p (dist z y)) ∂μ ≤
      ENNReal.ofReal ((2:ℝ)^p) * ((J+1:ℝ≥0∞)*ENNReal.ofReal (C*2^d)) := by
  let A := boundedExterior x (2*dist x y) J
  let q : ℝ≥0∞ := ENNReal.ofReal ((2:ℝ)^p)
  let f : X → ℝ≥0∞ := fun z => ENNReal.ofReal (inversePower (2*p) (dist z x))
  have hd : Measurable (fun z : X => dist z x) := (continuous_id.dist continuous_const).measurable
  have hA : MeasurableSet A := (measurableSet_le measurable_const hd).inter (measurableSet_le hd measurable_const)
  have hh : (∫⁻ z in A, ENNReal.ofReal (inversePower p (dist z x)*inversePower p (dist z y)) ∂μ) ≤ ∫⁻ z in A, q*f z ∂μ := by
    apply setLIntegral_mono' hA
    intro z hz
    calc
      _ ≤ ENNReal.ofReal ((2:ℝ)^p*inversePower (2*p) (dist z x)) := ENNReal.ofReal_le_ofReal (far_other_kernel p x y z hxy hz.1)
      _ = q*f z := by rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^p)]
  apply hh.trans
  rw [lintegral_const_mul' q f ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (show (∫⁻ z in A, f z ∂μ) ≤ _ by simpa [f,inversePower,hexp,A] using critical_bounded_exterior μ x (2*dist x y) C (by positivity) d J growth) _

#print axioms greenFarCriticalIntegral
end
end KiwiLean.S0003
