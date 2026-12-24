import KiwiLean.P5d.SmoothBracket

/-! From the smoothed local replacement bound to the two finite
Gaussian prices for the original iid walk. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Hybrid
noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {μ : ProbabilityMeasure (VectorD d)}
    {S : Matrix (Fin d) (Fin d) ℝ}

theorem WalkIID.direct_eq (h : WalkIID X (P : Measure Ω))
    (hμ : (P : Measure Ω).map (fun ω ↦ X ω 0) = (μ : Measure (VectorD d)))
    {F : ℕ → (ℕ → VectorD d) → ℕ} (hf : WordScore F) (k : ℕ) :
    direct μ k F = wordMean F X (P : Measure Ω) (2^k) := by
  let T (ω : Ω) (i : Fin (2^k)) := X ω i.val
  have hm : Measurable T := measurable_pi_iff.mpr (fun i ↦
    (measurable_pi_apply i.val).comp h.measurable)
  have he : HasLaw T (packet μ (2^k)) (P : Measure Ω) := by
    refine ⟨hm.aemeasurable,?_⟩
    have hw := (h.word (2^k)).independent.map_fun_eq_pi_map
      (fun i : Fin (2^k) ↦ ((measurable_pi_apply i.val).comp h.measurable).aemeasurable)
    exact hw.trans (congrArg Measure.pi (funext fun i : Fin (2^k) ↦
      (h.identical i.val).symm.map_eq.trans hμ))
  change (∫ v, (F (2^k) (extendWord v):ℝ) ∂packet μ (2^k)) = _
  have hi := hf.integrable (μ := packet μ (2^k)) (extendWord_measurable (2^k)) (2^k)
  rw [← he.integral_comp hi.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall (fun ω ↦
    congrArg (fun n : ℕ ↦ (n:ℝ)) (hf.eval_window (X ω) (2^k))))

theorem WalkIID.smoothed_prices (h : WalkIID X (P : Measure Ω))
    (hμ : (P : Measure Ω).map (fun ω ↦ X ω 0) = (μ : Measure (VectorD d)))
    (hc : ∀ᶠ k : ℕ in atTop, Smooth.LocalPrice μ (stepLaw S) k) :
    ∀ᶠ k : ℕ in atTop,
      finiteGaussian S (gapScore (168*(k:ℝ)^24)) (2^k) ≤ 16*expectedStrict P X (2^k) ∧
      expectedWeak P X (2^k) ≤ 16*finiteGaussian S (gapScore (-(72*(k:ℝ)^24))) (2^k) := by
  filter_upwards [priced_direct hc (centered_step S)] with k hk
  rw [h.direct_eq hμ (weak_wordScore d),h.direct_eq hμ (strict_wordScore d)] at hk
  exact hk

#print axioms WalkIID.direct_eq
#print axioms WalkIID.smoothed_prices
end
end KiwiLean.P5d
