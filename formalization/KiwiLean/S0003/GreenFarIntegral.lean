import KiwiLean.S0003.ExteriorKernelSeries
import KiwiLean.S0003.GreenProductBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Far-region Green product integral, exhibiting the exact negative
exponent of the separation. This is purely metric/measure theoretic. -/
namespace KiwiLean.S0003
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem greenFarIntegral (μ : Measure X) (x y : X) (C : ℝ)
    (hxy : 0 < dist x y) (hC : 0 ≤ C) (p d k : ℕ) (hk : 0 < k)
    (hexp : 2*p=d+k)
    (growth : ∀ r : ℝ, 0 < r → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C*r^d)) :
    ∫⁻ z in {z | 2*dist x y ≤ dist z x},
      ENNReal.ofReal (inversePower p (dist z x)*inversePower p (dist z y)) ∂μ ≤
      ENNReal.ofReal ((2:ℝ)^p) *
        ENNReal.ofReal (C*2^d/(2*dist x y)^k/(1-((1:ℝ)/2)^k)) := by
  let A : Set X := {z | 2*dist x y ≤ dist z x}
  let q : ℝ≥0∞ := ENNReal.ofReal ((2:ℝ)^p)
  let f : X → ℝ≥0∞ := fun z => ENNReal.ofReal (inversePower (2*p) (dist z x))
  have hd : Measurable (fun z : X => dist z x) := (continuous_id.dist continuous_const).measurable
  have hA : MeasurableSet A := measurableSet_le measurable_const hd
  have hfar : (∫⁻ z in A, ENNReal.ofReal (inversePower p (dist z x)*inversePower p (dist z y)) ∂μ) ≤
      ∫⁻ z in A, q * f z ∂μ := by
    apply setLIntegral_mono' hA
    intro z hz
    calc
      _ ≤ ENNReal.ofReal ((2:ℝ)^p*inversePower (2*p) (dist z x)) :=
        ENNReal.ofReal_le_ofReal (far_other_kernel p x y z hxy hz)
      _ = q*f z := by rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^p)]
  apply hfar.trans
  have hq : q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' q f hq]
  have h := exteriorKernelIntegral_explicit μ x (2*dist x y) C (by positivity) hC d k hk growth
  exact mul_le_mul_right (show (∫⁻ z in A, f z ∂μ) ≤ _ by simpa [f,inversePower,hexp,A] using h) _

#print axioms greenFarIntegral
end
end KiwiLean.S0003
