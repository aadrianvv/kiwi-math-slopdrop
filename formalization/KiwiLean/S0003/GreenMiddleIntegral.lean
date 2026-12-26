import KiwiLean.S0003.GreenProductBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

namespace KiwiLean.S0003
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def greenMiddle (x y : X) : Set X :=
  {z | dist x y/2 ≤ dist z x ∧ dist x y/2 ≤ dist z y ∧ dist z x ≤ 2*dist x y}

theorem greenMiddleIntegral (μ : Measure X) (x y : X) (C : ℝ)
    (hxy : 0 < dist x y) (p d : ℕ)
    (growth : μ (Metric.closedBall x (2*dist x y)) ≤ ENNReal.ofReal (C*(2*dist x y)^d)) :
    ∫⁻ z in greenMiddle x y,
      ENNReal.ofReal (inversePower p (dist z x)*inversePower p (dist z y)) ∂μ ≤
      ENNReal.ofReal (((2:ℝ)/dist x y)^(2*p)) * ENNReal.ofReal (C*(2*dist x y)^d) := by
  have hd : Measurable (fun z : X => dist z x) := (continuous_id.dist continuous_const).measurable
  have he : Measurable (fun z : X => dist z y) := (continuous_id.dist continuous_const).measurable
  have hM : MeasurableSet (greenMiddle x y) :=
    (measurableSet_le measurable_const hd).inter ((measurableSet_le measurable_const he).inter
      (measurableSet_le hd measurable_const))
  have houter : μ (greenMiddle x y) ≤ ENNReal.ofReal (C*(2*dist x y)^d) :=
    (measure_mono (show greenMiddle x y ⊆ Metric.closedBall x (2*dist x y) from fun _ hz => hz.2.2)).trans growth
  have hI : (∫⁻ z in greenMiddle x y,
      ENNReal.ofReal (inversePower p (dist z x)*inversePower p (dist z y)) ∂μ) ≤
      ∫⁻ _ in greenMiddle x y, ENNReal.ofReal (((2:ℝ)/dist x y)^(2*p)) ∂μ := by
    apply setLIntegral_mono' hM
    intro z hz
    exact ENNReal.ofReal_le_ofReal (away_two_kernel p x y z hxy hz.1 hz.2.1)
  apply hI.trans
  rw [setLIntegral_const]
  exact mul_le_mul_right houter _

#print axioms greenMiddleIntegral
end
end KiwiLean.S0003
