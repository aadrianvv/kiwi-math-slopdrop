import KiwiLean.P5d.FiniteGaussian

/-! Any realization of a Gaussian iid walk has the same mean for
each finite score as the corresponding Gaussian packet integral. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {d : ℕ} {X : Ω → ℕ → VectorD d} {S : Matrix (Fin d) (Fin d) ℝ}

theorem WalkIID.gaussian_mean (h : WalkIID X (P : Measure Ω))
    (hG : HasLaw (fun ω ↦ X ω 0) (stepLaw S : Measure (VectorD d)) (P : Measure Ω))
    {F : ℕ → (ℕ → VectorD d) → ℕ} (hF : WordScore F) (N : ℕ) :
    wordMean F X (P : Measure Ω) N = finiteGaussian S F N := by
  let T (ω : Ω) (i : Fin N) := X ω i.val
  have hm : Measurable T := measurable_pi_iff.mpr (fun i ↦
    (measurable_pi_apply i.val).comp h.measurable)
  have he : HasLaw T (packet (stepLaw S) N) (P : Measure Ω) := by
    refine ⟨hm.aemeasurable,?_⟩
    have hw := (h.word N).independent.map_fun_eq_pi_map
      (fun i : Fin N ↦ (h.identical i.val).aemeasurable_snd)
    exact hw.trans (congrArg Measure.pi (funext fun i : Fin N ↦
      (h.identical i.val).map_eq.symm.trans hG.map_eq))
  unfold finiteGaussian
  rw [← he.integral_comp (finiteGaussian_integrable S hF N).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall (fun ω ↦
    congrArg (fun n : ℕ ↦ (n:ℝ)) (hF.eval_window (X ω) N).symm))

#print axioms WalkIID.gaussian_mean
end
end KiwiLean.P5d
