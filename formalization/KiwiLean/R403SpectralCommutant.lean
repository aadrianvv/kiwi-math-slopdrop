import KiwiLean.R403SpectralLifts
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# R403 §4: passing from twisted translations to spectral cutoffs

Characteristic-function uniqueness and polarization suffice; no spectral
commutant theorem is invoked. We normalize translation parameters so that
the character on frequency θ is exp(i ⟪θ,y⟫).
-/

open Filter MeasureTheory ProbabilityTheory TopologicalSpace Set
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Joint scalar spectral measure for each vector. -/
def HasMoments (P : Set E → H →L[ℂ] H) (T : E → H →L[ℂ] H) : Prop :=
  ∀ x, ∃ σ : Measure E, IsFiniteMeasure σ ∧
    (∀ B, MeasurableSet B → (σ B).toReal = ‖P B x‖ ^ 2) ∧
    ∀ y, charFun σ y = ⟪x, T y x⟫

namespace Trace

lemma integrable_character (μ : Measure E) [IsFiniteMeasure μ] (y : E) :
    Integrable (fun θ : E ↦ Complex.exp (↑(inner ℝ θ y) * Complex.I)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  exact Eventually.of_forall fun θ ↦ by simp

lemma char_add (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (y : E) :
    charFun (μ + ν) y = charFun μ y + charFun ν y :=
  integral_add_measure (integrable_character μ y) (integrable_character ν y)

lemma commutant_identity {X T : H →L[ℂ] H} (hc : Commute X T)
    (hc' : Commute (star X) T) (x z : H) :
    ⟪x + X z, T (x + X z)⟫ + ⟪star X x - z, T (star X x - z)⟫ =
    ⟪x - X z, T (x - X z)⟫ + ⟪star X x + z, T (star X x + z)⟫ := by
  have he : T (X z) = X (T z) := by rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hc.eq]
  have he' : T (star X x) = star X (T x) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hc'.eq]
  simp only [map_add, map_sub, he, he', inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right]
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  ring

lemma commute_of_squared (Q X : H →L[ℂ] H) (hq : IsStarProjection Q)
    (h : ∀ x z, ‖Q (x + X z)‖ ^ 2 + ‖Q (star X x - z)‖ ^ 2 =
      ‖Q (x - X z)‖ ^ 2 + ‖Q (star X x + z)‖ ^ 2) :
    Commute X Q := by
  have he (x z : H) : ⟪Q x, Q z⟫ = ⟪x, Q z⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hq.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hq.isIdempotentElem.eq]
  have hr (x z : H) : RCLike.re ⟪x, X (Q z)⟫ = RCLike.re ⟪x, Q (X z)⟫ := by
    have hh := h x z
    simp only [map_add, map_sub, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), he,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] at hh
    linarith
  apply ContinuousLinearMap.ext
  intro z
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_right, map_sub, hr, sub_self]

/-- Passing a commutation through a spectral cutoff. Only the scalar
measures at the specified Borel set are needed in this argument. -/
theorem commute_cutoff {T : E → H →L[ℂ] H} {Q X : H →L[ℂ] H}
    (hq : IsStarProjection Q) {B : Set E}
    (hm : ∀ x, ∃ σ : Measure E, IsFiniteMeasure σ ∧
      (σ B).toReal = ‖Q x‖ ^ 2 ∧ ∀ y, charFun σ y = ⟪x, T y x⟫)
    (hc : ∀ y, Commute X (T y)) (hc' : ∀ y, Commute (star X) (T y)) :
    Commute X Q := by
  apply commute_of_squared Q X hq
  intro x z
  obtain ⟨μ₁, hf₁, h₁, he₁⟩ := hm (x + X z)
  obtain ⟨μ₂, hf₂, h₂, he₂⟩ := hm (star X x - z)
  obtain ⟨μ₃, hf₃, h₃, he₃⟩ := hm (x - X z)
  obtain ⟨μ₄, hf₄, h₄, he₄⟩ := hm (star X x + z)
  have he : μ₁ + μ₂ = μ₃ + μ₄ := by
    apply Measure.ext_of_charFun
    funext y
    rw [char_add, char_add, he₁, he₂, he₃, he₄]
    exact commutant_identity (hc y) (hc' y) x z
  have hu := congrArg (fun μ : Measure E ↦ (μ B).toReal) he
  simpa only [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    h₁, h₂, h₃, h₄] using hu

#print axioms commute_cutoff
end Trace
end KiwiLean.R403
