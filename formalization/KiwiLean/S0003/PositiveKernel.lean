import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-! A positive kernel inequality for finite or infinite nonnegative
energies. The class is closed under mixing by Tonelli. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped ENNReal NNReal
namespace Newton

variable {E T : Type*} [MeasurableSpace E] [MeasurableSpace T]
  (μ ν : Measure E) [SFinite μ] [SFinite ν]

def cost (K : E × E → ℝ≥0∞) := ∫⁻ x, K x ∂μ.prod ν

def Positive (K : E × E → ℝ≥0∞) : Prop :=
  cost μ ν K + cost μ ν K ≤ cost μ μ K + cost ν ν K

lemma two_mul_ennreal (a b : ℝ≥0∞) : a*b+a*b ≤ a*a+b*b := by
  by_cases ha : a = ∞
  · simp [ha]
  by_cases hb : b = ∞
  · simp [hb]
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  exact_mod_cast (show (a:ℝ) * b + a * b ≤ a * a + b * b by nlinarith [sq_nonneg ((a:ℝ)-b)])

lemma positive_outer {f : E → ℝ≥0∞} (m : Measurable f) :
    Positive μ ν (fun p => f p.1 * f p.2) := by
  unfold Positive cost
  rw [lintegral_prod_mul m.aemeasurable m.aemeasurable,
    lintegral_prod_mul m.aemeasurable m.aemeasurable,
    lintegral_prod_mul m.aemeasurable m.aemeasurable]
  exact two_mul_ennreal _ _

omit [SFinite μ] [SFinite ν] in
lemma positive_mul {K : E × E → ℝ≥0∞} (m : Measurable K) {c : ℝ≥0∞}
    (h : Positive μ ν K) : Positive μ ν (fun p => c*K p) := by
  unfold Positive cost
  simp only [lintegral_const_mul c m,← mul_add]
  exact mul_le_mul_right h _

omit [SFinite μ] [SFinite ν] in
lemma positive_cancel {K : E × E → ℝ≥0∞} (m : Measurable K) {c : ℝ≥0∞}
    (cp : c ≠ 0) (cf : c ≠ ∞)
    (h : Positive μ ν (fun p => c*K p)) : Positive μ ν K := by
  unfold Positive cost at h
  simp only [lintegral_const_mul c m,← mul_add] at h
  exact (ENNReal.mul_le_mul_iff_right cp cf).mp h

lemma positive_integral (γ : Measure T) [SFinite γ] {K : T → E × E → ℝ≥0∞}
    (m : Measurable (Function.uncurry K)) (h : ∀ᵐ t ∂γ, Positive μ ν (K t)) :
    Positive μ ν (fun p => ∫⁻ t, K t p ∂γ) := by
  have B (P Q : Measure E) [SFinite P] [SFinite Q] :
      cost P Q (fun p => ∫⁻ t, K t p ∂γ) = ∫⁻ t, cost P Q (K t) ∂γ :=
    (lintegral_lintegral_swap (μ := γ) (ν := P.prod Q) m.aemeasurable).symm
  have M (P Q : Measure E) [SFinite P] [SFinite Q] :
      Measurable (fun t => cost P Q (K t)) := m.lintegral_prod_right
  unfold Positive
  rw [B,B,B,← lintegral_add_left (M μ ν),← lintegral_add_left (M μ μ)]
  exact lintegral_mono_ae h

end Newton
end KiwiLean.S0003
