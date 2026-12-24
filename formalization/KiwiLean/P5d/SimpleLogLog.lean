import KiwiLean.P5d.SimpleExponent
import KiwiLean.P5d.ExponentialRate

/-! The signed-axis walk satisfies the sharp logarithmic rate automatically. -/
namespace KiwiLean.P5d.Simple
open MeasureTheory ProbabilityTheory Matrix Real
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {Y : Ω → ℕ → Direction d}

theorem signed_exponential
    (h : HasLaw (fun ω ↦ Y ω 0) (directions d) (P : Measure Ω)) :
    LightTails (steps Y) (P : Measure Ω) := by
  have : IsProbabilityMeasure (directions d) := h.isProbabilityMeasure_iff.mp inferInstance
  refine ⟨1,zero_lt_one,?_⟩
  intro L _
  exact h.integrable_comp (f := fun z ↦ exp (L (axis z))) .of_finite

theorem simple_loglog (hd : 2 ≤ d) (hm : Measurable Y)
    (hi : iIndepFun (fun n ω ↦ Y ω n) (P : Measure Ω))
    (h : ∀ n, HasLaw (fun ω ↦ Y ω n) (directions d) (P : Measure Ω)) :
    SmoothedRate P (steps Y) (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have he : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := PosDef.one
  have hc := (iid hm hi h).exponential_loglog hd (scalar_posDef he (inv_pos.mpr hp))
    (covariance (Y := Y) (h 0)) (signed_exponential (Y := Y) (h 0))
  unfold SmoothedRate at hc ⊢
  rwa [exponent_scalar hd he (inv_pos.mpr hp)] at hc

#print axioms signed_exponential
#print axioms simple_loglog
end
end KiwiLean.P5d.Simple
