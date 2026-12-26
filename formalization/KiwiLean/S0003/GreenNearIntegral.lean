import KiwiLean.S0003.LocalKernelIntegral
import KiwiLean.S0003.GreenProductBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Near either center, the two-kernel product integrates with the
right distance power; the coefficient is explicit. No unjustified
independence or Euclidean volume identity is used. -/
namespace KiwiLean.S0003
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem greenNearIntegral (μ : Measure X) (x y : X) (C : ℝ)
    (hxy : 0 < dist x y) (hC : 0 ≤ C) (p k : ℕ) (hk : 0 < k)
    (growth : ∀ r : ℝ, 0 < r → r ≤ dist x y/2 →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C*r^(p+k))) :
    ∫⁻ z in {z | 0 < dist z x ∧ dist z x ≤ dist x y/2},
      ENNReal.ofReal (inversePower p (dist z x)*inversePower p (dist z y)) ∂μ ≤
      ENNReal.ofReal (((2:ℝ)/dist x y)^p) *
        ENNReal.ofReal (C*2^p*(dist x y/2)^k/(1-((1:ℝ)/2)^k)) := by
  let A : Set X := {z | 0 < dist z x ∧ dist z x ≤ dist x y/2}
  let q : ℝ≥0∞ := ENNReal.ofReal (((2:ℝ)/dist x y)^p)
  let f : X → ℝ≥0∞ := fun z => ENNReal.ofReal (inversePower p (dist z x))
  have hd : Measurable (fun z : X => dist z x) := (continuous_id.dist continuous_const).measurable
  have hA : MeasurableSet A := (measurableSet_lt measurable_const hd).inter
    (measurableSet_le hd measurable_const)
  have hnear : (∫⁻ z in A, ENNReal.ofReal (inversePower p (dist z x)*inversePower p (dist z y)) ∂μ) ≤
      ∫⁻ z in A, q * f z ∂μ := by
    apply setLIntegral_mono' hA
    intro z hz
    calc
      _ ≤ ENNReal.ofReal (inversePower p (dist z x)*((2:ℝ)/dist x y)^p) :=
        ENNReal.ofReal_le_ofReal (near_other_kernel p x y z hxy hz.2)
      _ = q*f z := by
        rw [ENNReal.ofReal_mul (by unfold inversePower; positivity)]
        exact mul_comm _ _
  apply hnear.trans
  have hq : q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' q f hq]
  exact mul_le_mul_right (localKernelIntegral_explicit μ x (dist x y/2) C
    (by positivity) hC p k hk growth) _

#print axioms greenNearIntegral
end
end KiwiLean.S0003
