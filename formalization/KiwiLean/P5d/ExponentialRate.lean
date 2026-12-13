import KiwiLean.P5d.SmoothChoose
import KiwiLean.P5d.SmoothPrices
import KiwiLean.P5d.SmoothRate

/-! The finite-exponential-moment sharpening. A finite Gaussian-noise
replacement is sufficient. No strong coupling theorem is assumed. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Real
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {X : Ω → ℕ → VectorD d}

def LightTails (X : Ω → ℕ → VectorD d) (μ : Measure Ω) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ L : VectorD d →L[ℝ] ℝ, ‖L‖ < r →
    Integrable (fun ω ↦ exp (L (X ω 0))) μ

theorem WalkIID.light_of_norm (h : WalkIID X (P : Measure Ω)) {r : ℝ} (hr : 0 < r)
    (hi : Integrable (fun ω ↦ exp (r*‖X ω 0‖)) (P : Measure Ω)) :
    LightTails X (P : Measure Ω) := by
  refine ⟨r,hr,fun L hL ↦ ?_⟩
  have hm := (measurable_pi_apply 0).comp h.measurable
  apply hi.mono' ((L.continuous.measurable.comp hm).exp.aestronglyMeasurable)
  refine Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr ((le_abs_self _).trans ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hL.le (norm_nonneg _))))

theorem WalkIID.exponential_loglog (h : WalkIID X (P : Measure Ω))
    (hd : 2 ≤ d) (hs : S.PosDef) (he : stepCovariance X (P : Measure Ω) = S)
    (hm : LightTails X (P : Measure Ω)) : SmoothedRate P X S := by
  let μ : ProbabilityMeasure (VectorD d) :=
    P.map (fun ω ↦ X ω 0)
  have hμ : (P : Measure Ω).map (fun ω ↦ X ω 0) = (μ : Measure (VectorD d)) := rfl
  have hp := Smooth.eventual_local_price h (by omega) hs hμ he hm
  exact h.loglog_of_gap_prices hd hs (h.smoothed_prices hμ hp)

theorem WalkIID.exponential_loglog_of_norm (h : WalkIID X (P : Measure Ω))
    (hd : 2 ≤ d) (hs : S.PosDef) (he : stepCovariance X (P : Measure Ω) = S)
    {r : ℝ} (hr : 0 < r) (hi : Integrable (fun ω ↦ exp (r*‖X ω 0‖)) (P : Measure Ω)) :
    LogLogBound (expectedStrict P X) (exponent S) (692 + exponent S * log 2) ∧
    LogLogBound (expectedWeak P X) (exponent S) (692 + exponent S * log 2) ∧
    ∀ᵐ ω ∂(P : Measure Ω),
      LogLogBound (fun n ↦ (strictLis n (X ω):ℝ)) (exponent S) (696 + exponent S * log 2) ∧
      LogLogBound (fun n ↦ (weakLis n (X ω):ℝ)) (exponent S) (696 + exponent S * log 2) :=
  h.exponential_loglog hd hs he (h.light_of_norm hr hi)

#print axioms WalkIID.exponential_loglog
#print axioms WalkIID.exponential_loglog_of_norm
end
end KiwiLean.P5d